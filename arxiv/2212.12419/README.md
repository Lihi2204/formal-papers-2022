# Estimation of Expected Shortfall under Various Experimental Conditions

Lean 4 formalization of **Jana Jurečková, Jan Kalina, and Jan Večeř**, *"Estimation of Expected Shortfall under Various Experimental Conditions"*, `arXiv:2212.12419v1` (https://arxiv.org/abs/2212.12419).

## Formalization Notes

The notes below record the compiled mathematical discrepancies and hypothesis clarifications observed in Jana Jurečková, Jan Kalina, and Jan Večeř, *"Estimation of Expected Shortfall under Various Experimental Conditions"*, `arXiv:2212.12419v1`, together with their compiling Lean 4 counterexamples, non-vacuity witnesses, and amended statements in `namespace Papers.arxiv_2212_12419` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 3.1 and Equation (3.3) (`main.tex:186-211`)

#### Compiled Source Statement
In Section 3 (`arXiv:2212.12419v1`, Theorem 3.1 at `main.tex:186-209`), for observations $X_1, \dots, X_n$ with ascending order statistics $X_{n:1} \le \dots \le X_{n:n}$ and $\alpha \in (0, 1)$, display equation (3.3) writes the empirical Expected Shortfall estimator obtained by minimizing the empirical check loss as:
$$\widehat{\mathsf{CVaR}}_\alpha(X) = \frac{1}{\left\lfloor n(1-\alpha)\right\rfloor}\sum_{i=\left\lfloor n(1-\alpha)\right\rfloor}^n X_{n:i} = {\left\lfloor n(1-\alpha)\right\rfloor}^{-1}\min_{\xi\in\mathbb{R}}\sum_{i=1}^n \rho_\alpha(X_i - \xi) + \bar{X}_n.$$

#### Discrepancy Explanation
There are two discrepancies in the printed formula:
1. **Lower summation index**: In 1-indexed order-statistic notation $X_{n:1} \le \dots \le X_{n:n}$, the upper $(1 - \alpha)$-tail consists of the $m = \lfloor n(1-\alpha)\rfloor$ largest observations $X_{n:n-m+1}, \dots, X_{n:n}$ (equivalently `TauCeti.orderStatistic j X` for $j \ge k$ in `Fin n`, where $k = n - m$). Writing the lower summation limit as $i = \lfloor n(1-\alpha)\rfloor$ sums $n - \lfloor n(1-\alpha)\rfloor + 1$ terms while dividing by $\lfloor n(1-\alpha)\rfloor$. For example, on the strictly increasing positive sample $n = 4$, $\alpha = 3/4$, and $X = (1, 2, 3, 4)$, the tail count is $\lfloor n(1-\alpha)\rfloor = 1$ and both `expectedShortfall (empiricalMeasure Finset.univ X) (3 / 4)` and the minimized check-loss expression equal $4$, whereas the printed sum evaluates to $(1 + 2 + 3 + 4)/1 = 10$.
2. **Non-integer $n(1-\alpha)$**: When $n(1-\alpha)$ is not an integer, the exact minimum over $\xi \in \mathbb{R}$ of $\bar{X}_n + (n(1-\alpha))^{-1}\sum_{i=1}^n \rho_\alpha(X_i - \xi)$ (which equals `expectedShortfall (empiricalMeasure Finset.univ X) α`) uses weight $(n(1-\alpha))^{-1}$ and assigns fractional weight $(k + 1 - n\alpha)/(n(1-\alpha))$ to $X_{(k)}$ ($k = \lfloor n\alpha\rfloor$), matching `discreteCVaR k X` when $\alpha = k / n$. For instance, on $n = 4$, $\alpha = 5/8$, and $X = (1, 2, 3, 4)$, the true empirical $\mathsf{CVaR}_{5/8}$ (and `(n(1 - α))⁻¹`-weighted check-loss minimum) is $11/3$, using $\lfloor 4(1 - 5/8)\rfloor^{-1} = 1$ in front of the check-loss minimum gives $17/4$, the unweighted top-$\lfloor 4(1 - 5/8)\rfloor = 1$ average equals $4$, and the literal 1-indexed sum from $i = 1$ to $4$ equals $10$.

#### Compiling Counterexamples and Amended Theorems
- **Counterexamples**: `Papers.arxiv_2212_12419.printed_eq_B4a_counterexample` ($n = 4$, $\alpha = 3/4$, $X = (1, 2, 3, 4)$) and `Papers.arxiv_2212_12419.printed_eq_B4a_nonint_counterexample` ($n = 4$, $\alpha = 5/8$, $X = (1, 2, 3, 4)$) in `Papers/arxiv_2212_12419/EmpiricalShortfall.lean`.
- **Amended Theorems & Standing-Hypothesis Witness**: `Papers.arxiv_2212_12419.isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo` (exact weighted tail identity and `expectedShortfall (empiricalMeasure Finset.univ X) α` equality for any $\alpha \in [k/n, (k+1)/n] \cap (0, 1)$), `Papers.arxiv_2212_12419.exists_isLeast_sampleMean_add_inv_mul_sum_quantileLoss` (universal existence over $\alpha \in (0, 1)$), `Papers.arxiv_2212_12419.sampleMean_add_inv_mul_sum_quantileLoss_orderStatistic`, `Papers.arxiv_2212_12419.isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss` (`discreteCVaR k X` specialization at $\alpha = k/n$), and `Papers.arxiv_2212_12419.section3_hypotheses_nonvacuous` in `Papers/arxiv_2212_12419/EmpiricalShortfall.lean`.

---

### 2. Equations (4.4) and (4.8) (`main.tex:255-263` and `main.tex:279-287`)

#### Compiled Source Statement
In Section 4 (`arXiv:2212.12419v1`, equation (4.4) at `main.tex:255-263` and equation (4.8) at `main.tex:279-287`), the credal upper probabilities
$$v(B) = \sup\{F(B) : F \in \mathcal{H}\} \quad (B \neq \emptyset), \qquad w(B) = \sup\{F^*(B) : F^* \in \mathcal{H}^*\} \quad (B \neq \emptyset)$$
(with $v(\emptyset) = w(\emptyset) = 0$) are stated to be pseudo-capacities (`IsPseudoCapacity`) in the sense of (2.1).

#### Discrepancy Explanation
While properties (2.1)(a)–(c) (normalization, monotonicity, and upward continuity along monotone sequences of sets) hold unconditionally for `upperProb 𝓗` (`tendsto_upperProb_iUnion` and `ProbabilityTheory.upperProb` lemmas), the 2-alternating submodularity axiom (2.1)(e), $w(A \cup B) + w(A \cap B) \le w(A) + w(B)$, fails generically for upper envelopes of parametric probability families, including:
1. the exact additive Gaussian measurement-error convolution family $\{(\mu_V.\mathrm{map}(\sqrt{\delta}\,\cdot)) * \mu_X \mid \delta \in [0, \Delta]\}$ with $X, V \sim N(0, 1)$ and any $\Delta > 0$ on $A = (-\infty, -1) \cup (-1/2, 1/2)$ and $B = (-1/2, 1/2) \cup (1, \infty)$; and
2. the fourth-order approximated Gaussian density family $\mathcal{H}^*$ in (4.6) around $N(0, 1)$, on both $\delta \in (0, \Delta]$ and $\delta \in [0, \Delta]$ for every valid parameter pair $(0 < \Delta < 2,\, 1 \le K,\, K\Delta \le 2)$.

However, the downstream quantile and Expected Shortfall bounds (4.9), (4.10), and (4.13) do **not** require `upperProb` to be 2-alternating: they follow directly and unconditionally from the fact that the upper CDF envelope $W(x) = \sup_{F \in \mathcal{H}} F(x)$ (`upperCdfEnvelope`) is a valid `IsCdf` pointwise dominating every member of the family (`isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero`, `cvar_upperCdfEnvelope_le_approxCdf_gaussianReal_zero`, and `cvar_approxCdf_gaussianReal_zero_le_sSup`).

#### Compiling Disproofs and Standing-Hypothesis Witnesses
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2212_12419.upperProb_gaussianScale_conv_not_isPseudoCapacity`, `Papers.arxiv_2212_12419.upperProb_gaussianScale_map_not_isPseudoCapacity`, and `Papers.arxiv_2212_12419.upperProb_gaussianScale_not_isPseudoCapacity` in `Papers/arxiv_2212_12419/MeasurementError.lean`; `Papers.arxiv_2212_12419.upperProb_approxDensityFamily_not_isPseudoCapacity` and `Papers.arxiv_2212_12419.upperProb_approxDensityFamilyIcc_not_isPseudoCapacity` in `Papers/arxiv_2212_12419/GaussianApproximation.lean`.
- **Standing-Hypothesis Non-Vacuity Witnesses**: `Papers.arxiv_2212_12419.stdNormal_satisfies_section4_hypotheses` (with exact fourth moment $\mathbb{E}[V^4] = 3$) and `Papers.arxiv_2212_12419.approxDensityFamily_stdNormal_members_valid` in `Papers/arxiv_2212_12419/GaussianBounds.lean`.

---

### 3. Equation (4.7) (`main.tex:274-277`)

#### Compiled Source Statement
In Section 4 (`arXiv:2212.12419v1`, equation (4.7), `main.tex:274-277`), for $f^*_{\delta,\kappa}(z) = f_0(z) + \frac{\delta}{2} f_0''(z) + \kappa\frac{\delta^2}{24} f_0^{(4)}(z)$ ($0 < \delta \le \Delta$, $1 \le \kappa \le K$), the compiled source writes:
$$\sup_{\delta\le \Delta, \kappa\le K}\sup_{z\in\mathbb{R}}\left|f^*_{\delta,\kappa}(z)-f_0(z)\right|\le \frac{CK}{12}\Delta^2+o(\Delta^2).$$

#### Discrepancy Explanation
Because $f^*_{\delta,\kappa}(z) - f_0(z) = \frac{\delta}{2} f_0''(z) + \kappa \frac{\delta^2}{24} f_0^{(4)}(z)$, whenever $f_0''(z) \neq 0$ (for example, for the standard normal density $f_0 = \psi$ at $z = 0$, where $\psi''(0) = -\psi(0) < 0$), the leading term is linear of order $\Theta(\Delta)$ rather than $O(\Delta^2)$.

#### Compiling Counterexample and Amended Bound
- **Counterexample**: `Papers.arxiv_2212_12419.printed_eq_4_7_counterexample` in `Papers/arxiv_2212_12419/MeasurementError.lean` (verified on $f_0 = \mathrm{gaussianPDFReal}\ 0\ 1$, arbitrary $K \ge 1$, and $z = 0$, showing $\neg\, O(\Delta^2)$ as $\Delta \to 0^+$ and failure of $(CK/12)\Delta^2 + o(\Delta^2)$ for every $C \in \mathbb{R}$, together with standing-hypothesis witness `stdNormal_satisfies_section4_hypotheses`).
- **Amended Bound**: `Papers.arxiv_2212_12419.abs_approxDensity_sub_le` in `Papers/arxiv_2212_12419/MeasurementError.lean`, proving $|f^*_{\delta,\kappa}(z) - f_0(z)| \le (\Delta / 2)|f_0''(z)| + K(\Delta^2 / 24)|f_0^{(4)}(z)|$ for all $0 \le \delta \le \Delta$ and $0 \le \kappa \le K$.

---

### 4. Theorem 5.1, Equation (5.8), and Monotonicity in $\gamma$ and $\alpha$ (`main.tex:406-452`)

#### Compiled Source Statement
In Section 5.1 (`arXiv:2212.12419v1`, Theorem 5.1 at `main.tex:406-417`), for the Pareto-spliced distribution $F_{\gamma,\alpha}$ defined in (5.7) with $\gamma > 1$ and $F_0^{-1}(\alpha) > 0$, display equation (5.8) prints the Expected Shortfall as:
$$\mathsf{CVaR}_{\gamma,\alpha} = (1-\alpha)^{-1}\int_\alpha^1 F_{\gamma,\alpha}^{-1}(t)\,dt = \mathsf{CVaR}_{F_0,\alpha} + (1-\gamma)^{-1}F_0^{-1}(\alpha),$$
followed by `"hence it is increasing with γ"` (`main.tex:416`) and `"turn out to be increasing with an increasing γ and with a decreasing α"` in the $\chi^2_1$ Table 2 prose (`main.tex:438` and Table 2 at `main.tex:436-452`).

#### Discrepancy Explanation
For $x > F_0^{-1}(\alpha)$ (equivalently $t \in (\alpha, 1)$), $F_{\gamma,\alpha}(x) = G_{\gamma,\alpha}(x) = 1 - (1-\alpha)(F_0^{-1}(\alpha)/x)^\gamma$ depends on $F_0$ only through $F_0^{-1}(\alpha)$, giving $F_{\gamma,\alpha}^{-1}(t) = F_0^{-1}(\alpha)((1-\alpha)/(1-t))^{1/\gamma}$ and exact Expected Shortfall
$$\mathsf{CVaR}_{\gamma,\alpha} = (1-\alpha)^{-1}\int_\alpha^1 F_{\gamma,\alpha}^{-1}(t)\,dt = \frac{\gamma}{\gamma - 1}F_0^{-1}(\alpha) = F_0^{-1}(\alpha) + (\gamma - 1)^{-1}F_0^{-1}(\alpha)$$
(matching the $\varepsilon = 1$ specialization of equation (5.11) in Theorem 5.2). Consequently:
1. whenever $F_0^{-1}(\alpha) > 0$, $\mathsf{CVaR}_{\gamma,\alpha}$ is strictly **decreasing** (not increasing) in $\gamma > 1$, and the unconditional mean over $(0, 1)$ equals $\int_0^\alpha F_0^{-1}(t)\,dt + (1-\alpha)\frac{\gamma}{\gamma-1}F_0^{-1}(\alpha)$; and
2. for $F_0 = \chi^2_1$, $\alpha \mapsto (\chi^2_1)^{-1}(\alpha)$ is strictly increasing on $(0, 1)$ (`strictMonoOn_quantile_chiSquaredMeasure_one`), so $\mathsf{CVaR}_{\gamma,\alpha}$ is strictly **increasing** in $\alpha$ (not increasing with a decreasing $\alpha$, i.e., `¬ AntitoneOn`), even though Table 2's inaccurate formula $\mathsf{CVaR}_{F_0,\alpha} + (1-\gamma)^{-1}F_0^{-1}(\alpha)$ appears non-monotone or inverted.

In `main.tex:425-430` of the proof, the integration-by-parts boundary term $(1-\alpha)F_0^{-1}(\alpha)$ was omitted and $\int_0^\alpha F_0^{-1}(t)\,dt$ was incorrectly equated with $\mathsf{CVaR}_{F_0,\alpha}$ with a sign discrepancy on $(\gamma-1)^{-1}$. Table 2 (`main.tex:436-452`) numerically tabulates the incorrect printed right-hand side of (5.8) rather than the true $\mathsf{CVaR}_{\gamma,\alpha}$.

#### Compiling Disproofs and Amended Theorems
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2212_12419.printed_thm_pareto_counterexample` and `Papers.arxiv_2212_12419.printed_thm_pareto_mono_counterexample` in `Papers/arxiv_2212_12419/HeavyTail.lean` (verified on $F_0 = \mathrm{cdf}(\mathrm{Pareto}(1, 2))$ with $\alpha = 3/4$ and $\gamma = 2$, $\gamma_1 = 2 < \gamma_2 = 3$).
  - `Papers.arxiv_2212_12419.printed_thm_pareto_chiSquared_counterexample`, `Papers.arxiv_2212_12419.strictAntiOn_cvar_splicedParetoCdf_gamma_chiSquared_one`, `Papers.arxiv_2212_12419.strictMonoOn_quantile_chiSquaredMeasure_one`, `Papers.arxiv_2212_12419.strictMonoOn_cvar_splicedParetoCdf_alpha_chiSquared_one`, and `Papers.arxiv_2212_12419.not_antitoneOn_cvar_splicedParetoCdf_alpha_chiSquared_one` in `Papers/arxiv_2212_12419/HuberContamination.lean`.
- **Amended Theorems**: `Papers.arxiv_2212_12419.cvar_splicedParetoCdf`, `Papers.arxiv_2212_12419.expectedShortfall_splicedParetoCdf`, `Papers.arxiv_2212_12419.choquetDistortedLoss_splicedParetoCdf`, `Papers.arxiv_2212_12419.setIntegral_genInvCdf_splicedParetoCdf_unit`, and `Papers.arxiv_2212_12419.strictAntiOn_cvar_splicedParetoCdf_gamma` (`HeavyTail.lean`), plus their `chiSquaredMeasure 1` instantiations (`cvar_splicedParetoCdf_chiSquared_one`, `setIntegral_genInvCdf_splicedParetoCdf_unit_chiSquared_one`) in `HuberContamination.lean`.

---

### 5. Section 5.2 Table 3 $\varepsilon$-Monotonicity Prose (`main.tex:503-532`, `main.tex:508`)

#### Compiled Source Statement
In the numerical illustration of Section 5.2 (`arXiv:2212.12419v1`, `main.tex:508`), the prose states that for $F_0 = \chi^2_1$ and $\alpha = 0.96$:
`"The values of CVaR_{γ,α} turn out to be increasing with an increasing ε and with a decreasing γ (for a fixed ε > 0)."`

#### Discrepancy Explanation
By equation (5.11) of Theorem 5.2,
$$\mathsf{CVaR}_{\gamma,\alpha}(\varepsilon) = (1 - \varepsilon)\,\mathsf{CVaR}_{F_0,\alpha} + \varepsilon \frac{\gamma}{\gamma - 1} F_0^{-1}(\alpha)$$
is strictly increasing in $\varepsilon \in [0, 1]$ if and only if $\mathsf{CVaR}_{F_0,\alpha} < \frac{\gamma}{\gamma - 1} F_0^{-1}(\alpha)$, and strictly decreasing in $\varepsilon \in [0, 1]$ if and only if $\frac{\gamma}{\gamma - 1} F_0^{-1}(\alpha) < \mathsf{CVaR}_{F_0,\alpha}$. For $F_0 = \chi^2_1$ at $\alpha = 24/25 = 0.96$, $\gamma = 2$ yields strictly increasing values in $\varepsilon$, whereas $\gamma = 5$ satisfies $\frac{5}{4} F_0^{-1}(0.96) < \mathsf{CVaR}_{F_0, 0.96}$ and yields strictly **decreasing** values in $\varepsilon$ (as in fact appears in the $\gamma = 5$ column of Table 3, `main.tex:526-530`: `5.98, 5.97, 5.91, 5.84, 5.77`).

#### Compiling Dichotomy and Disproof Theorems
- **Exact Characterization & Refutation**: `Papers.arxiv_2212_12419.not_monotoneOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five` (explicit `¬ MonotoneOn` disproof), `Papers.arxiv_2212_12419.strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, `Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, `Papers.arxiv_2212_12419.choquetDistortedLoss_huberParetoCdf_eq_of_expectedShortfall_eq`, `Papers.arxiv_2212_12419.strictMonoOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_two`, and `Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five` in `Papers/arxiv_2212_12419/HuberContamination.lean`.

---

### 6. Section 2 Concavity Requirement for Choquet Coherence and Submodularity (`main.tex:127-133`)

#### Compiled Source Statement
In Section 2 (`arXiv:2212.12419v1`, `main.tex:127-133`), for a non-decreasing function $\Phi : [0, 1] \to [0, 1]$ satisfying $\Phi(0) = 0$ and $\Phi(1) = 1$, the distorted Choquet expected loss (2.3) is followed by:
`"The functionals of type (2.3) represent a general class of coherent measures in the sense of Artzner et al. (1999)."`

#### Discrepancy Explanation
While monotonicity, cash-translation equivariance, and positive homogeneity hold for every probability distortion `IsDistortionFun Φ` (`choquetExpectation_comp_measureReal_mono`, `choquetExpectation_comp_measureReal_add_const`, `choquetExpectation_comp_measureReal_smul_of_nonneg`), both the pseudo-capacity submodularity axiom (2.1)(e) and Artzner subadditivity / coherence (`IsCoherentRiskMeasure`) hold in general only when $\Phi$ is **concave** on $[0, 1]$ (`isPseudoCapacity_comp_measureReal`, `isCoherentRiskMeasure_choquetExpectation_bcf`). For the strictly convex distortion $\Phi(t) = t^2$ on `P = uniformMeasure 0 1`, submodularity fails on $A = [0, 1/2]$, $B = [1/2, 1]$ ($1 + 0 > 1/4 + 1/4$) and subadditivity fails on $f(x) = \max(0, \min(1, 1 - 2x))$ and $g(x) = \max(0, \min(1, 2x - 1))$ ($\rho(f + g) = 1/3 > 1/12 + 1/12 = \rho(f) + \rho(g)$).

#### Compiling Disproof and Amended Theorems
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2212_12419.sq_comp_uniformMeasure_not_isPseudoCapacity_and_not_isCoherentRiskMeasure` in `Papers/arxiv_2212_12419/ChoquetShortfall.lean`.
- **Amended Theorems**: `Papers.arxiv_2212_12419.isMonotoneCapacity_comp_measureReal`, `Papers.arxiv_2212_12419.isPseudoCapacity_comp_measureReal`, and `Papers.arxiv_2212_12419.isCoherentRiskMeasure_choquetExpectation_bcf` in `Papers/arxiv_2212_12419/ChoquetShortfall.lean`.

---

### 7. Equation (5.9) Piecewise Right-Branch Formula (`main.tex:459-464`)

#### Compiled Source Statement
In Section 5.2 (`arXiv:2212.12419v1`, equation (5.9), `main.tex:459-464`), $\widetilde{F}_{\gamma,\alpha}$ is defined on `main.tex:459` by $\widetilde{F}_{\gamma,\alpha}(x) = (1 - \varepsilon) F_0(x) + \varepsilon F_{\gamma,\alpha}(x)$, and its explicit piecewise branch for $x > F_0^{-1}(\alpha)$ at `main.tex:463` is printed as:
$$F_0(x) + \varepsilon(1 - \alpha)\left(F_0^{-1}(\alpha)/x\right)^\gamma.$$

#### Discrepancy Explanation
Expanding $(1 - \varepsilon)F_0(x) + \varepsilon G_{\gamma,\alpha}(x)$ for $x > F_0^{-1}(\alpha)$ gives $(1-\varepsilon)F_0(x) + \varepsilon - \varepsilon(1-\alpha)(F_0^{-1}(\alpha)/x)^\gamma$ (consistent with `main.tex:459`, equation (5.10) at `main.tex:472`, and equation (5.11) of Theorem 5.2 at `main.tex:482`). Line `main.tex:463` omits the $(1-\varepsilon)$ factor on $F_0(x)$ and the $+\varepsilon$ baseline shift while printing $+$ instead of $-$, so the literal expression at `main.tex:463` exceeds $1$ for large $x$ (for instance on $F_0 = \chi^2_1$ with $\alpha = 24/25$, $\gamma = 2$, $\varepsilon = 1/2$, and $x = 18 > F_0^{-1}(0.96)$).

#### Compiling Counterexample and Faithful Model
- **Counterexample**: `Papers.arxiv_2212_12419.printed_eq_contam2_branch_counterexample` in `Papers/arxiv_2212_12419/HuberContamination.lean`.
- **Faithful Definition & Downstream Formula**: `Papers.arxiv_2212_12419.huberParetoCdf` (`Defs.lean`) and `Papers.arxiv_2212_12419.shortfallDistortion_one_sub_huberParetoCdf` / `Papers.arxiv_2212_12419.choquetDistortedLoss_huberParetoCdf` (`HuberContamination.lean`).

---

### 8. Theorem 5.2 Hypotheses: Strict Quantile Positivity and $\varepsilon \in [0, 1]$ (`main.tex:457`, `main.tex:479-487`)

#### Compiled Source Statement
In Section 5.2 (`arXiv:2212.12419v1`), the model setup at `main.tex:457` assumes $F_0(0) < \alpha < 1$, whereas the statement of Theorem 5.2 at `main.tex:480` prints the boundary condition $F_0(0) \le \alpha$ together with $\gamma > 1$ and $0 \le \varepsilon < 1$ (while `main.tex:486` notes $F_0^{-1}(\alpha) > 0$ for the monotonicity remark).

#### Formalization Clarification
In `Papers/arxiv_2212_12419/HuberContamination.lean`, the formalizations of equation (5.11) (`Papers.arxiv_2212_12419.choquetDistortedLoss_huberParetoCdf`, `Papers.arxiv_2212_12419.expectedShortfall_huberParetoCdf`) and its comparative statics (`Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma`, `Papers.arxiv_2212_12419.strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, `Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff`) make explicit the baseline regularity hypotheses (`Integrable id μ₀`, `Continuous (cdf μ₀)`) and assume strict quantile positivity `0 < μ₀.quantile α`—which is implied by the strict inequality $F_0(0) < \alpha$ in `main.tex:457` (see `Papers.arxiv_2212_12419.genInvCdf_pos_of_apply_zero_lt` in `Papers/arxiv_2212_12419/HeavyTail.lean`) rather than the boundary $F_0(0) \le \alpha$ printed at `main.tex:480`, where the Pareto tail threshold $A_{\gamma,\alpha} = (1-\alpha)^{1/\gamma} F_0^{-1}(\alpha)$ can degenerate at $0$. In addition, the formalized theorems generalize the contamination weight range from $0 \le \varepsilon < 1$ to $\varepsilon \in [0, 1]$, subsuming the pure Pareto-tail endpoint $\varepsilon = 1$ of Theorem 5.1.

## Source & Attribution

- **Title**: *Estimation of Expected Shortfall under Various Experimental Conditions*
- **Author(s)**: Jana Jurečková, Jan Kalina, Jan Večeř
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.12419 (`arXiv:2212.12419v1`); arXiv stat.ME (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled definitions, lemmas, propositions, and theorems across Sections 2–5 of `arXiv:2212.12419v1` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero `sorry`. Two printed discrepancies in equations `(3.3)` and `(4.7)` are repaired alongside explicit counterexamples (using strictly increasing samples for `(3.3)` and arbitrary `K ≥ 1` for `(4.7)`). In Section 2 (`main.tex:133`), monotonicity, translation equivariance, and positive homogeneity hold for every distortion function, whereas submodularity and Artzner coherence require concavity (demonstrated by an explicit counterexample for `Φ(t) = t²` on `uniformMeasure 0 1`). Finally, five printed claims that fail as stated (the 2-alternating submodularity property in `(4.4)` and `(4.8)`, the printed formula `(5.8)` and Table 2 monotonicity in `γ` and `α` in Theorem 5.1 / Table 2, the literal piecewise right-tail branch in `(5.9)` at `main.tex:463`, and the blanket increasing-in-`ε` prose for Table 3) are formally refuted under standard Lean axioms alongside standing-hypothesis non-vacuity witnesses and unconditional proofs of all sound downstream bounds (`(4.9)`, `(4.10)`, `(4.13)`, the amended Theorem 5.1 formulas, and Theorem 5.2); see `## Refuted Key Results` below and `## Formalization Notes`. Numerical illustration tables in Sections 4.1, 5.1, and 5.2 (Tables 1–3) are backed by formal proofs of their underlying Gaussian, Pareto, and `χ²₁` analytical formulas and comparative statics (including Table 1 monotonicity in `(Δ, K)`).

## Refuted Key Results

1. **Credal Upper Probability Submodularity — Equations (4.4) (`main.tex:255-263`) and (4.8) (`main.tex:279-287`, `arXiv:2212.12419v1`)**:
   **Disproofs**: `Papers.arxiv_2212_12419.upperProb_gaussianScale_conv_not_isPseudoCapacity`, `Papers.arxiv_2212_12419.upperProb_gaussianScale_map_not_isPseudoCapacity`, and `Papers.arxiv_2212_12419.upperProb_gaussianScale_not_isPseudoCapacity` (equation `(4.4)`, for every `Δ > 0`, in `Papers/arxiv_2212_12419/MeasurementError.lean`), and `Papers.arxiv_2212_12419.upperProb_approxDensityFamily_not_isPseudoCapacity` and `Papers.arxiv_2212_12419.upperProb_approxDensityFamilyIcc_not_isPseudoCapacity` (equation `(4.8)`, for all `0 < Δ < 2`, `1 ≤ K`, `K * Δ ≤ 2`, in `Papers/arxiv_2212_12419/GaussianApproximation.lean`).
   **Standing-Hypothesis Non-Vacuity Witnesses**: `Papers.arxiv_2212_12419.stdNormal_satisfies_section4_hypotheses` (with exact `E[V⁴] = 3`) and `Papers.arxiv_2212_12419.approxDensityFamily_stdNormal_members_valid` (`Papers/arxiv_2212_12419/GaussianBounds.lean`).
   **Documentation**: `## Formalization Notes` Item 2.
   **Downstream results not formalized (depend on refuted (4.4) / (4.8))**: None — axioms `(2.1)(a)-(c)` hold unconditionally (`Papers.arxiv_2212_12419.tendsto_upperProb_iUnion`), and the downstream quantile/Expected Shortfall bounds `(4.9)`, `(4.10)`, and `(4.13)` are proved unconditionally from the upper CDF envelope `upperCdfEnvelope` without assuming `IsPseudoCapacity`.

2. **Theorem 5.1, Equation (5.8), and Monotonicity in $\gamma$ and $\alpha$ — Theorem 5.1 (`main.tex:406-417`) and Table 2 (`main.tex:436-452`, `arXiv:2212.12419v1`)**:
   **Disproofs**: `Papers.arxiv_2212_12419.printed_thm_pareto_counterexample`, `Papers.arxiv_2212_12419.printed_thm_pareto_mono_counterexample`, and `Papers.arxiv_2212_12419.strictAntiOn_cvar_splicedParetoCdf_gamma` (`Papers/arxiv_2212_12419/HeavyTail.lean`), plus `Papers.arxiv_2212_12419.printed_thm_pareto_chiSquared_counterexample`, `Papers.arxiv_2212_12419.strictAntiOn_cvar_splicedParetoCdf_gamma_chiSquared_one`, `Papers.arxiv_2212_12419.strictMonoOn_quantile_chiSquaredMeasure_one`, `Papers.arxiv_2212_12419.strictMonoOn_cvar_splicedParetoCdf_alpha_chiSquared_one`, and `Papers.arxiv_2212_12419.not_antitoneOn_cvar_splicedParetoCdf_alpha_chiSquared_one` (refuting both the increasing-in-`γ` claim at `main.tex:416, 438` and the `"with a decreasing α"` claim at `main.tex:438`, in `Papers/arxiv_2212_12419/HuberContamination.lean`).
   **Documentation**: `## Formalization Notes` Item 4.
   **Downstream results not formalized (depend on refuted (5.8))**: None — the repaired Expected Shortfall and unconditional-mean formulas (`Papers.arxiv_2212_12419.cvar_splicedParetoCdf`, `Papers.arxiv_2212_12419.setIntegral_genInvCdf_splicedParetoCdf_unit`) and Section 5.2 Theorem 5.2 are proved in full; only the numerical entries in Table 2 reflect the printed right-hand side of `(5.8)`.

3. **Section 5.2 Table 3 Blanket $\varepsilon$-Monotonicity Prose — Numerical Illustration (`main.tex:508`, `arXiv:2212.12419v1`)**:
   **Disproof & Characterization**: `Papers.arxiv_2212_12419.not_monotoneOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five` and `Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five` (disproving monotonicity in $\varepsilon$ on `χ²₁` at $\alpha = 0.96$, $\gamma = 5$), alongside `Papers.arxiv_2212_12419.strictMonoOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_two` ($\gamma = 2$) and the general dichotomy `Papers.arxiv_2212_12419.strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff` / `Papers.arxiv_2212_12419.strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff` (`Papers/arxiv_2212_12419/HuberContamination.lean`).
   **Documentation**: `## Formalization Notes` Item 5.
   **Downstream results not formalized (depend on refuted Table 3 prose)**: None.

4. **Section 2 Unconditional Coherence / Submodularity of Distorted Choquet Expectations — Prose after `(2.3)` (`main.tex:127-133`, `arXiv:2212.12419v1`)**:
   **Disproof**: `Papers.arxiv_2212_12419.sq_comp_uniformMeasure_not_isPseudoCapacity_and_not_isCoherentRiskMeasure` (`Papers/arxiv_2212_12419/ChoquetShortfall.lean`), showing for the non-concave distortion `Φ(t) = t²` on `uniformMeasure 0 1` that both `IsPseudoCapacity` and `IsCoherentRiskMeasure` fail, alongside `Papers.arxiv_2212_12419.isMonotoneCapacity_comp_measureReal` and `Papers.arxiv_2212_12419.isCoherentRiskMeasure_choquetExpectation_bcf` showing monotonicity/translation/homogeneity hold without concavity and full coherence holds under concavity.
   **Documentation**: `## Formalization Notes` Item 6.
   **Downstream results not formalized (depend on unconditional coherence without concavity)**: None — equation `(2.5)` uses the concave shortfall distortion `shortfallDistortion α` (`concaveOn_shortfallDistortion`).

5. **Equation (5.9) Piecewise Right-Branch Formula — Equation (5.9) (`main.tex:463`, `arXiv:2212.12419v1`)**:
   **Disproof**: `Papers.arxiv_2212_12419.printed_eq_contam2_branch_counterexample` (`Papers/arxiv_2212_12419/HuberContamination.lean`), showing on `χ²₁` at `α = 24 / 25`, `γ = 2`, `ε = 1 / 2`, `x = 18` that the literal printed branch `F₀(x) + ε(1 - α)(q / x)^γ` (omitting `(1 - ε)` and `+ ε` from `main.tex:459`) strictly exceeds `1` and disagrees with `huberParetoCdf F₀ γ α ε x`.
   **Documentation**: `## Formalization Notes` Item 7.
   **Downstream results not formalized (depend on literal `main.tex:463` branch)**: None — `main.tex:459`, equation `(5.10)` at `main.tex:472`, and equation `(5.11)` of Theorem 5.2 use the true `(1 - ε) F₀(x) + ε F_{γ,α}(x)` formula (`huberParetoCdf`).

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Core Definitions (Sections 2–5) | `Papers/arxiv_2212_12419/Defs.lean` | `IsPseudoCapacity`, `isPseudoCapacity_measureReal`, `choquetExpectation`, `choquetExpectation_eq_choquetIntegral`, `choquetDistortedLoss`, `shortfallDistortion`, `measurementErrorCdf`, `measurementErrorDensity`, `approxDensity`, `approxCdf`, `approxDensityFamily`, `approxDensityFamilyIcc`, `approxCdfFamily`, `upperCdfEnvelope`, `huberStrassenCapacity`, `paretoThreshold`, `paretoTailCdf`, `splicedParetoCdf`, `huberParetoCdf` (reusing `Statistics.quantileLoss`, `Statistics.checkLoss`, `Statistics.sampleMean`, `Statistics.empiricalMeasure`) |
| Section 2: Choquet Expected Utility and Expected Shortfall | `Papers/arxiv_2212_12419/ChoquetShortfall.lean` | `isDistortionFun_shortfallDistortion`, `concaveOn_shortfallDistortion`, `isMonotoneCapacity_comp_measureReal`, `isPseudoCapacity_comp_measureReal`, `isPseudoCapacity_shortfallDistortion_measureReal`, `choquetExpectation_of_distorted_tail`, `choquetExpectation_comp_measureReal_eq_choquetDistortedLoss`, `choquetExpectation_comp_measureReal_mono`, `choquetExpectation_comp_measureReal_add_const`, `choquetExpectation_comp_measureReal_smul_of_nonneg`, `choquetExpectation_comp_measureReal_add_le`, `isCoherentRiskMeasure_choquetExpectation_bcf`, `sq_comp_uniformMeasure_not_isPseudoCapacity_and_not_isCoherentRiskMeasure`, `isCoherentRiskMeasure_choquetExpectation_shortfallDistortion`, `setIntegral_shortfallDistortion_Ioi_eq_expectedShortfall`, `choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall`, `choquetDistortedLoss_shortfallDistortion_eq_inv_mul_setIntegral_genInvCdf` |
| Section 3: Nonparametric Estimation of Expected Shortfall (Theorem 3.1) | `Papers/arxiv_2212_12419/EmpiricalShortfall.lean` | `quantileLoss_eq_paper_checkLoss`, `quantileLoss_eq_statistics_checkLoss`, `inv_one_sub_mul_quantileLoss_add_eq`, `inv_one_sub_mul_integral_quantileLoss_add_integral_eq_rockafellarUryasevObj`, `isLeast_range_inv_one_sub_mul_quantileLoss_add_integral`, `empiricalMeasureOfFintype_eq_empiricalMeasure`, `sum_quantileLoss_orderStatistic_le`, `isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss_of_mem_Ioo`, `exists_isLeast_sampleMean_add_inv_mul_sum_quantileLoss`, `sampleMean_add_inv_mul_sum_quantileLoss_orderStatistic`, `isLeast_range_sampleMean_add_inv_mul_sum_quantileLoss`, `printed_eq_B4a_counterexample`, `printed_eq_B4a_nonint_counterexample`, `section3_hypotheses_nonvacuous` |
| Section 4: Measurement Errors, Ibragimov Stability, and Lemma 4.1 | `Papers/arxiv_2212_12419/MeasurementError.lean` | `measurementErrorCdf_cdf_eq_cdf_conv`, `hasDerivAt_measurementErrorCdf`, `isUnimodalPDF_measurementErrorDensity_of_logConcave`, `isSymmUnimodalPDF_measurementErrorDensity_of_logConcave`, `isLittleO_measurementErrorDensity`, `isLittleO_measurementErrorCdf`, `isLittleO_measurementErrorDensity_of_isNegInvariant`, `isLittleO_measurementErrorCdf_of_isNegInvariant`, `abs_approxDensity_sub_le`, `printed_eq_4_7_counterexample`, `tendsto_upperProb_iUnion`, `genInvCdf_upperCdfEnvelope_le`, `cvar_le_of_cdf_le`, `upperProb_gaussianScale_not_isPseudoCapacity`, `upperProb_gaussianScale_map_not_isPseudoCapacity`, `upperProb_gaussianScale_conv_not_isPseudoCapacity` |
| Section 4.1: Gaussian Approximations and Envelope Regularity | `Papers/arxiv_2212_12419/GaussianApproximation.lean` | `deriv_gaussianPDFReal_zero`, `iteratedDeriv_three_gaussianPDFReal_zero`, `deriv_gaussianPDFReal_zero_one`, `iteratedDeriv_three_gaussianPDFReal_zero_one`, `approxCdf_gaussianReal_zero_one`, `approxDensity_gaussianPDFReal_zero_one`, `approxCdf_gaussianReal_zero`, `approxDensity_gaussianPDFReal_zero_pos`, `integral_approxDensity_gaussianPDFReal_zero`, `isCdf_approxCdf_gaussianReal_zero`, `approxCdf_gaussianReal_zero_neg`, `continuous_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero`, `isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero`, `upperProb_approxDensityFamily_not_isPseudoCapacity`, `upperProb_approxDensityFamilyIcc_not_isPseudoCapacity` |
| Section 4.1: Gaussian Tail Bounds, Maximizers, and Table 1 | `Papers/arxiv_2212_12419/GaussianBounds.lean` | `integrableOn_genInvCdf_approxCdf_gaussianReal_zero`, `integrableOn_genInvCdf_upperCdfEnvelope_gaussianReal_zero`, `cvar_upperCdfEnvelope_le_approxCdf_gaussianReal_zero`, `bddAbove_cvar_approxCdfFamily_gaussianReal_zero`, `cvar_approxCdf_gaussianReal_zero_le_sSup`, `cdf_gaussianReal_zero_one_sqrt_three_lt`, `cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico`, `sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq`, `leftTail_cvar_eq_cvar_one_sub`, `sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_one_twentyfifth`, `sSup_cvar_approxCdfFamily_gaussianReal_zero_one_mono`, `sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_mono`, `approxDensityFamily_stdNormal_members_valid`, `stdNormal_satisfies_section4_hypotheses` |
| Sections 5 & 5.1: Huber–Strassen Capacity and Pareto Tail (Theorem 5.1) | `Papers/arxiv_2212_12419/HeavyTail.lean` | `le_huberStrassenCapacity_of_nonempty`, `isPseudoCapacity_huberStrassenCapacity`, `huberStrassenCapacity_eq_upperProb_contaminationNeighborhood`, `paretoTailCdf_eq_cdf_paretoMeasure`, `paretoTailCdf_genInvCdf`, `isCdf_splicedParetoCdf`, `genInvCdf_splicedParetoCdf_of_mem_Ioc`, `genInvCdf_splicedParetoCdf_of_mem_Ioo`, `setIntegral_genInvCdf_splicedParetoCdf_Ioo`, `cvar_splicedParetoCdf`, `expectedShortfall_splicedParetoCdf`, `choquetDistortedLoss_splicedParetoCdf`, `setIntegral_genInvCdf_splicedParetoCdf_unit`, `strictAntiOn_cvar_splicedParetoCdf_gamma`, `printed_thm_pareto_counterexample`, `printed_thm_pareto_mono_counterexample` |
| Section 5.2 & Tables 2–3: Huber Contamination and `χ²₁` Instantiations | `Papers/arxiv_2212_12419/HuberContamination.lean` | `huberParetoCdf_mem_cdfContaminationNeighborhood`, `isCdf_huberParetoCdf`, `shortfallDistortion_one_sub_huberParetoCdf`, `setIntegral_shortfallDistortion_huberParetoCdf_Ioi`, `choquetDistortedLoss_huberParetoCdf`, `expectedShortfall_huberParetoCdf`, `strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma`, `strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, `strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, `expectedShortfall_chiSquaredMeasure_one`, `cvar_splicedParetoCdf_chiSquared_one`, `strictMonoOn_quantile_chiSquaredMeasure_one`, `strictMonoOn_cvar_splicedParetoCdf_alpha_chiSquared_one`, `not_antitoneOn_cvar_splicedParetoCdf_alpha_chiSquared_one`, `choquetDistortedLoss_huberParetoCdf_chiSquared_one`, `strictMonoOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_two`, `strictAntiOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five`, `not_monotoneOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five`, `printed_thm_pareto_chiSquared_counterexample`, `printed_eq_contam2_branch_counterexample` |
