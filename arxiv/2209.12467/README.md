# Convergence Rate of the (1+1)-ES on Locally Strongly Convex Functions with Lipschitz Continuous Gradient

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2209.12467v4**, establishing almost-sure upper and lower linear convergence-rate bounds for the `(1+1)`-evolution strategy with success-based step-size adaptation on locally strongly convex objective functions with Lipschitz continuous gradient on $\mathbb{R}^d$.

## Formalization Notes

This document records two minor statement discrepancies identified while formalizing Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto, *"Convergence rate of the (1+1)-evolution strategy on locally strongly convex functions with lipschitz continuous gradient"* (`arXiv:2209.12467v4`, `template.tex`). Both discrepancies have self-contained formal counterexamples and joint non-vacuity witnesses in `Papers/arxiv_2209_12467/Errata.lean` under standard Lean axioms.

---

### 1. Sublevel-Set Equivalence in Definition 3 (`def:problem`)

### Source statement (`template.tex`, lines 482–495)

Definition 3 (`def:problem`, line 487) defines the local transformed class $\mathcal{T}^\gamma(f)$ for a threshold $\gamma \in \mathbb{R}$ as the set of measurable functions $h : \mathbb{R}^d \to \mathbb{R}$ possessing a unique global minimizer $x^{\mathrm{opt}} \in \mathbb{R}^d$ and a strictly increasing function $g : \mathbb{R} \to \mathbb{R}$ such that

$$h(x) = g\bigl(f(x - x^{\mathrm{opt}})\bigr) \quad \text{for all } x \in \{x' \in \mathbb{R}^d \mid h(x') \le \gamma\}.$$

Proposition 3 (`prop:f-norm`, lines 558–580; proof in Appendix A.3, lines 2400–2416) and Theorem 14 (`theorem:lower`, lines 1680–1741) then conclude that whenever $h(\tilde{m}_0) \le \gamma$, the `(1+1)`-ES trajectory $\{\tilde{\theta}_t\}$ on $h$ coincides identically with the translated trajectory $\{S(\theta_t)\}$ on $f$ via Proposition 1(3) (`prop:invariance`, lines 390–393).

### Formalization note and counterexample

Proposition 1(3) requires agreement on the sublevel set of the **reference** function $g(f(x - x^{\mathrm{opt}}))$, whereas the literal condition $\forall x,\; h(x) \le \gamma \implies h(x) = g(f(x - x^{\mathrm{opt}}))$ (`Papers.arxiv_2209_12467.classTUnrepaired`) only constrains $h$ where $h(x) \le \gamma$. It permits $h(x) > \gamma \ge g(f(x - x^{\mathrm{opt}}))$ at points where the reference objective would accept a step:

1. **One-step trajectory disagreement** (`Papers.arxiv_2209_12467.erratum_classT_unrepaired_counterexample`): For $d = 1$, $f(x) = \frac{1}{2}\|x\|^2$ (`SatisfiesAsm1 1 1 f`), $\gamma = 2$, and $h(x) = 10$ on $\frac{1}{4} \le \|x\| \le \frac{3}{4}$ and $f(x)$ elsewhere (`h ∈ classTUnrepaired 2 f` with $g = \mathrm{id}$ and $x^{\mathrm{opt}} = 0$), starting at $m_0 = e_0$ ($h(m_0) = \frac{1}{2} \le 2$) with step $z = -\frac{1}{2} e_0$ yields `esNext p h θ₀ z ≠ esNext p f θ₀ z`.
2. **High-dimensional stochastic refutation of Proposition 3 and Theorem 14** (`Papers.arxiv_2209_12467.erratum_prop_f_norm_and_thm1_unrepaired_counterexample`): In dimension $d > 3$, let $f(x) = \frac{1}{2}\|x\|^2 \in \mathcal{S}_{d, 1, 1}$, $\gamma = 2$, and
   $$h(x) = \begin{cases} 0 & \text{if } x = 0, \\ 1/2 & \text{if } x = e_0, \\ 10 & \text{otherwise.} \end{cases}$$
   Then $h \in \mathcal{T}_{\mathrm{unrepaired}}^2(f)$ with unique global minimum $0$ and $h(e_0) \le 2$. Under i.i.d. $\mathcal{N}(0, I_d)$ perturbations on an infinite product probability space, every candidate $e_0 + \sigma_t z_t$ almost surely misses $\{0, e_0\}$, so $h$ rejects every step almost surely (`IsUpperConvergenceRate P p h 0 θ₀ z 0`), directly negating both Theorem 14 (`¬ (Real.exp (-0) ≤ Real.exp (-upperConvRateBound p 1 f))`) and Proposition 3's `limsup` equality (`eq:limsup`).

### Amended formulation and non-vacuity

Adding sublevel-set coincidence $\{x \mid h(x) \le \gamma\} = \{x \mid g(f(x - x^{\mathrm{opt}})) \le \gamma\}$ (`Papers.arxiv_2209_12467.classT`) matches the intended local-model semantics of Proposition 1(3) (where $h$ modifies $g(f(\cdot - x^{\mathrm{opt}}))$ only strictly above $\gamma$). Under `classT`, Proposition 3 (`Papers.arxiv_2209_12467.prop_f_norm`) and Theorem 14 (`Papers.arxiv_2209_12467.thm_upper_convergence_rate`) hold unconditionally, and `Papers.arxiv_2209_12467.joint_nonvacuity_main_theorems` exhibits a high-dimensional non-isotropic strongly convex quadratic $f \in \mathcal{S}_{d, 1, 2}$ and nonlinear transform $h(x) = \exp(f(x - x^{\mathrm{opt}})) \in \mathcal{T}^\gamma(f)$ inhabiting all hypotheses simultaneously.

---

### 2. Asymptotic Limit vs. Two-Sided Scaling in Corollary 15(iii) (`cor:upper`)

### Source statement (`template.tex`, lines 1744–1766)

Corollary 15 (`cor:upper`, Eq. `eq:order_B`, lines 1754–1763) considers fixed $0 < L \le U$, $d$-independent $q^{\mathrm{low}} \in (\Phi(-\sqrt{2/\pi}), 1/2)$ and $q^{\mathrm{high}} < 1/2$, and $d$-dependent hyperparameters $(\alpha_\uparrow, \alpha_\downarrow)$ satisfying $\Phi((\alpha_\downarrow / \alpha_\uparrow)\Phi^{-1}(q^{\mathrm{low}})) < q^{\mathrm{high}}$ and $q^{\mathrm{low}} < p_{\mathrm{target}} < q^{\mathrm{high}}$, and writes

$$\lim_{d \to \infty} \inf_{h \in \mathcal{P}_{d, L, U}^\gamma} \frac{B_{d, L, U}^{\mathrm{upper}}}{\min\{L / E_{\mathcal{Q}}, \log(\alpha_\uparrow / \alpha_\downarrow)\}} \in (0, \infty),$$

explaining in prose (lines 1762–1765) that $B_{d, L, U}^{\mathrm{upper}} \in \Omega(\min\{L / E_{\mathcal{Q}}, \log(\alpha_\uparrow / \alpha_\downarrow)\})$ as $d \to \infty$.

### Formalization note and counterexample

Because $(\alpha_\uparrow, \alpha_\downarrow)$ are allowed to depend arbitrarily on $d$ subject only to the stated inequalities, the normalized infimum is bounded away from $0$ and $\infty$ for large $d$ ($\Theta(1)$ scaling), but the sequence in $d$ need not converge to a single limit as $d \to \infty$:

- **Counterexample** (`Papers.arxiv_2209_12467.erratum_cor_upper_nonconvergence_counterexample`): For $L = U = 1$ (where $E_{\mathcal{Q}} = d$ for every $f \in \mathcal{S}_{d, 1, 1}$, and the infimum over $\mathcal{P}_{d, L, U}^\gamma$ equals `sInf (normalizedUpperRate (p d) L '' classS d L U)` by `Papers.arxiv_2209_12467.sInf_normalizedUpperRate_classP_eq`), choosing a fixed target success probability $p_{\mathrm{target}}(d) = t = \frac{1}{2} - \eta$ strictly inside $(q^{\mathrm{low}}, q^{\mathrm{high}})$ and alternating $\log(\alpha_\uparrow(d)/\alpha_\downarrow(d)) = \varepsilon_0 / (d + 1)$ for even $d$ and $\log(\alpha_\uparrow(d)/\alpha_\downarrow(d)) = 1$ for odd $d$ satisfies every hypothesis of Corollary 15, yet forces the normalized infimum to be $\ge \eta / 4$ on all sufficiently large even $d$ and $\le \eta / 8$ on all sufficiently large odd $d$, so no limit $\ell \in \mathbb{R}$ exists.

### Amended formulation and non-vacuity

Replacing the limit notation with uniform positive finite asymptotic bounds (`Papers.arxiv_2209_12467.cor_upper` and `Papers.arxiv_2209_12467.cor_upper_liminf_limsup`) preserves every hypothesis of Corollary 15 verbatim and proves the exact $\Theta(\min\{L / E_{\mathcal{Q}}, \log(\alpha_\uparrow / \alpha_\downarrow)\})$ scaling established in lines 1796–1848 of the paper: there exist $D > 3$ and constants $0 < c_{\mathrm{lo}} \le c_{\mathrm{hi}}$ such that for all $d \ge D$ and all $f \in \mathcal{S}_{d, L, U}$,

$$c_{\mathrm{lo}} \le \frac{B_{d, L, U}^{\mathrm{upper}}}{\min\{L / E_{\mathcal{Q}}, \log(\alpha_\uparrow / \alpha_\downarrow)\}} \le c_{\mathrm{hi}},$$

and consequently $0 < \liminf_{d \to \infty} (\cdots) \le \limsup_{d \to \infty} (\cdots) < \infty$. Non-vacuity is witnessed jointly with Theorems 14 and 16 in `Papers.arxiv_2209_12467.joint_nonvacuity_main_theorems`.

## Source & Attribution

- **Title**: *Convergence rate of the (1+1)-evolution strategy on locally strongly convex functions with lipschitz continuous gradient*
- **Author(s)**: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, Youhei Akimoto
- **Copyright**: Copyright © 2022–2025 Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, Youhei Akimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12467 (`arXiv:2209.12467`, formalized version `arXiv:2209.12467v4`); DOI: https://doi.org/10.1109/TEVC.2023.3266955; *IEEE Transactions on Evolutionary Computation*, vol. 28, no. 2, pp. 501–515, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an adaptation/derivative of the paper's mathematical statements; all proof code is newly authored and licensed under Apache-2.0. These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2209.12467v4`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2209_12467` and are proved under standard Lean axioms:

- **Stochastic `(1+1)`-ES model (Section II)**: Exact state space $\Theta = \mathbb{R}^d \times \mathbb{R}$ (`ESState d` over `EuclideanSpace ℝ (Fin d)`), step size $\sigma_t = \exp(\eta_t)$, success-based `1/5`-type adaptation (`ESParams`, `esStep`, `esNext`), deterministic trajectories (`esPath`), stochastic Markov chains (`esChain`) driven by i.i.d. isotropic Gaussian vectors (`stdGaussian (EuclideanSpace ℝ (Fin d))`), natural filtration (`esFiltration`), logarithmic convergence-rate predicates (`IsConvergenceRate`, `IsUpperConvergenceRate`, `IsLowerConvergenceRate`), Assumptions 1 and 2 (`SatisfiesAsm1`, `SatisfiesAsm2`), and transformed local function classes $\mathcal{S}_{d,L,U}$, $\mathcal{T}^\gamma(f)$, and $\mathcal{P}_{d,L,U}^\gamma$ (`classS`, `classT`, `classP`).
- **Invariance, martingale strong law, and `f`-to-norm rate transfer (Section II.B–C, Appendices A.1–A.3)**: Strictly increasing post-composition, translation, and sublevel-set invariance (Proposition 1), the martingale strong law criterion for almost-sure `limsup` and `liminf` drift rates (Proposition 2), almost-sure non-hitting of fixed points in dimension $d \ge 1$, and equivalence between norm convergence on $h \in \mathcal{T}^\gamma(f)$ and objective-value convergence on $f$ (Proposition 3).
- **First-order expansion, logarithmic progress moments, and success probability (Sections III.A–C, Appendices B–E)**: Gaussian Poincaré inequality and moment bounds for the quadratic remainder $\mathcal{Q}_z(\theta)$ (Lemma 4), high-dimensional satisfaction of Assumption 2 (Corollary 5), single-step expected quality gain via negative correlation (Lemma 6), `F`-distribution tail integrability and `L^2` bounds for logarithmic progress in dimension $d > 3$ (Lemma 7), two-sided Gaussian CDF/quantile bounds on success probability (Lemma 8, Corollary 9), and interval properties for $I_q$, $I_q^{\mathrm{high}}(q^{\mathrm{low}})$, and $Q$ (Lemma 10).
- **Piecewise log-plus drift potential and main convergence-rate bounds (Sections IV–V, Appendices F–I)**: Piecewise potential $V(\theta)$ and pointwise step bounds across step-size regimes (Lemma 11), uniform negative conditional drift (Corollary 12), summable conditional variance series (Lemma 13), the main almost-sure upper convergence-rate bound $\exp(-\mathrm{cr}_{\mathrm{upper}}) \le \exp(-B_{d,L,U}^{\mathrm{upper}}) < 1$ (Theorem 14), uniform high-dimensional $\Theta(\min\{L / E_{\mathcal{Q}}, \log(\alpha_\uparrow / \alpha_\downarrow)\})$ scaling and the symmetric quadratic trace identity $L / E_{\mathcal{Q}} = L / \mathrm{Tr}(H)$ (Corollary 15), and the universal almost-sure lower convergence-rate bound $\exp(-\mathrm{cr}_{\mathrm{lower}}) \ge \exp(-1/d)$ (Theorem 16).
- **Empirical simulations (Section IV.D)**: Section IV.D of `arXiv:2209.12467v4` presents numerical experiments and empirical convergence plots on Sphere, Ellipsoid, and Attractive Sector functions; those numerical simulations are empirical illustrations rather than mathematical theorems, whereas the analytical quadratic trace formula $E_{\mathcal{Q}} = \mathrm{Tr}(H)$ used to evaluate their theoretical rate factors is formalized in `UpperConvergenceRate.lean`.
- **Statement discrepancies and non-vacuity (`## Formalization Notes`, `Errata.lean`)**: Two statement discrepancies in `arXiv:2209.12467v4` (the sublevel-set condition in Definition 3 and asymptotic oscillation vs. two-sided bounds in Corollary 15(iii)) are documented in `## Formalization Notes` with formal counterexamples and a joint non-vacuity witness in `Errata.lean`.

## Module Architecture

| Module | LOC | Role |
|:--- | ---: |:--- |
| `Papers/arxiv_2209_12467.lean` | 64 | Root umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2209_12467/Defs.lean` | 621 | Algorithm 1, Definitions 1–3, Assumptions 1–2, filtration, and function classes |
| `Papers/arxiv_2209_12467/BasicProperties.lean` | 496 | Filtration freezing, `StrongConvexOn`/PL/Lipschitz gradient properties, Gaussian CDF/quantile API |
| `Papers/arxiv_2209_12467/InvarianceAndMartingale.lean` | 648 | Propositions 1–3 and almost-sure non-hitting of points under Gaussian steps |
| `Papers/arxiv_2209_12467/FirstOrderBounds.lean` | 898 | Lemma 4 (Gaussian Poincaré bound), Corollary 5 ($d \to \infty$ Assumption 2), Lemma 6 (quality gain) |
| `Papers/arxiv_2209_12467/LogProgressBounds.lean` | 597 | Lemma 7 ($F(1, d-1)$ tail bound) and `L^1`/`L^2`/exponential integrability of log-progress |
| `Papers/arxiv_2209_12467/SuccessProbability.lean` | 1095 | Lemma 8, Corollary 9, and Lemma 10 (success probability thresholds and admissible intervals) |
| `Papers/arxiv_2209_12467/Potential.lean` | 710 | Drift potential (`potential`) and Lemma 11 (pointwise potential decrease bounds) |
| `Papers/arxiv_2209_12467/PotentialDrift.lean` | 699 | Corollary 12 (expected conditional potential drift across small, large, and reasonable $\bar{\sigma}$) |
| `Papers/arxiv_2209_12467/PotentialVariance.lean` | 347 | Lemma 13 (`L^2` integrability and almost-sure conditional variance series convergence) |
| `Papers/arxiv_2209_12467/UpperConvergenceRate.lean` | 1349 | Theorem 14, uniform $d \to \infty$ asymptotics, quadratic trace identity, and Corollary 15 |
| `Papers/arxiv_2209_12467/LowerConvergenceRate.lean` | 500 | Theorem 16 ($\exp(-1/d)$ almost-sure lower convergence-rate bound) |
| `Papers/arxiv_2209_12467/Errata.lean` | 830 | Counterexamples for the two discrepancies in `## Formalization Notes` and joint non-vacuity witness |

## Section-by-Section Theorem Correspondence

All Lean names below live in `namespace Papers.arxiv_2209_12467`.

| Paper Item (`arXiv:2209.12467v4`) | TeX Label | Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| Algorithm 1 / Definition 1 (Markov chain, `§II.A`) | `def:algorithm` | `ESParams`, `ESState`, `esSigma`, `esStep`, `esNext`, `esPath`, `esChain`, `esFiltration` | `Defs.lean` |
| Target probability (`p_target`, `§II.A`) | `eq:p_target-def` | `ESParams.pTarget`, `ESParams.pTarget_pos`, `ESParams.pTarget_lt_one` | `Defs.lean` |
| Proposition 1 (Invariance) | `prop:invariance` | `esChain_comp_strictMono`, `esChain_comp_sub`, `esChain_eq_of_eq_on_sublevel` | `InvarianceAndMartingale.lean` |
| Definition 2 (Convergence rates) | `def:convergence` | `logDistRate`, `IsConvergenceRate`, `IsUpperConvergenceRate`, `IsLowerConvergenceRate` | `Defs.lean` |
| Proposition 2 (Martingale rate criterion) | `prop:convergence_rate` | `ae_limsup_rate_le_of_condExp_le`, `ae_le_liminf_rate_of_condExp_ge` | `InvarianceAndMartingale.lean` |
| Definition 3 (Function classes $\mathcal{S}, \mathcal{T}^\gamma, \mathcal{P}^\gamma$) | `def:problem` | `classS`, `classT`, `classP` (literal wording: `classTUnrepaired`) | `Defs.lean` |
| Assumption 1 ($L$-strong convexity, $U$-smoothness) | `asm:L_U_2diff` | `IsStronglyConvexOn`, `IsLipschitzSmoothOn`, `SatisfiesAsm1`, `isStronglyConvexOn_iff_strongConvexOn`, `SatisfiesAsm1.two_mul_L_mul_le_norm_gradient_sq` | `Defs.lean`, `BasicProperties.lean` |
| Proposition 3 (`f`-to-norm equivalence) | `prop:f-norm` | `prop_f_norm_limsup`, `prop_f_norm_liminf`, `prop_f_norm` | `InvarianceAndMartingale.lean` |
| Lemma 4 ($\mathcal{Q}_z(\theta)$ mean, variance, half-space) | `lemma:variance` | `lemma_variance_mean`, `lemma_variance_var`, `lemma_variance_half`, `variance_le_integral_norm_gradient_sq_stdGaussian` | `FirstOrderBounds.lean` |
| Assumption 2 (Concentration condition) | `asm:tr_cond` | `vStd`, `supVStd`, `kappaInf`, `SatisfiesAsm2` | `Defs.lean` |
| Corollary 5 ($d \ge D \implies$ Assumption 2) | `cor:tr_cond` | `cor_tr_cond` | `FirstOrderBounds.lean` |
| Lemma 6 (Expected single-step quality gain) | `lemma:qualitygain` | `chebyshev_sum_neg_corr`, `lemma_qualitygain` | `FirstOrderBounds.lean` |
| Lemma 7 (Log-progress exponential moment, $d > 3$) | `lemma:variancebound` | `logProgress`, `integrable_exp_abs_logProgress`, `lemma_variancebound`, `integral_sq_logProgress_le` | `LogProgressBounds.lean` |
| Lemma 8 (Two-sided success probability bounds) | `lemma:successprobability` | `successProb`, `normSigma`, `lemma_successprobability_lower_strict`, `lemma_successprobability_upper_strict`, `lemma_successprobability` | `SuccessProbability.lean` |
| Corollary 9 ($\bar{\sigma}$ thresholds $B_\theta^{\mathrm{high}}, B_\theta^{\mathrm{low}}$) | `cor:successprobability` | `bHigh`, `bLow`, `cor_successprobability_large`, `cor_successprobability_small` | `SuccessProbability.lean` |
| Lemma 10 (Uniform thresholds and $I_q, I_q^{\mathrm{high}}, Q$) | `lemma:cases` | `bInfHigh`, `bSupLow`, `intervalIq`, `intervalIqHigh`, `constQ`, `lemma_cases_i`–`lemma_cases_vi`, `exists_qLow_qHigh_of_mem_intervalIq` | `SuccessProbability.lean` |
| Drift potential $V(\theta)$ (`§IV`) | `def:potential` | `logPlus`, `supMeanQ`, `potentialS`, `potentialEll`, `potentialW`, `potentialV`, `potential` | `Potential.lean` |
| Lemma 11 (Pointwise potential step bounds) | `lemma:potential_decrease` | `lemma_potential_decrease_upper`, `lemma_potential_decrease_lower`, `lemma_potential_decrease_small`, `lemma_potential_decrease_large`, `abs_potential_next_sub_le` | `Potential.lean` |
| Corollary 12 (Expected conditional potential drift) | `cor:expected_potential_decrease` | `cor_expected_potential_decrease_small`, `cor_expected_potential_decrease_large`, `cor_expected_potential_decrease_reasonable`, `cor_expected_potential_decrease` | `PotentialDrift.lean` |
| Lemma 13 (Summable conditional variance series) | `lemma:v_variance_bound` | `potentialStepSqBound`, `condVar_potential_ae_le`, `lemma_v_variance_bound` | `PotentialVariance.lean` |
| **Theorem 14** (Upper convergence-rate bound) | `theorem:lower` | `IsAdmissiblePair`, `pairDrift`, `upperConvRateBound`, `thm_upper_convergence_rate_ae`, `thm_upper_convergence_rate`, `thm_upper_convergence_rate_ge` | `UpperConvergenceRate.lean` |
| **Corollary 15** ($d \to \infty$ scaling & quadratic trace) | `cor:upper` | `normalizedUpperRate`, `sInf_normalizedUpperRate_classP_eq`, `cor_upper`, `cor_upper_liminf_limsup`, `div_supMeanQ_ge`, `supMeanQ_quadFormObj_eq_trace`, `div_supMeanQ_quadFormObj_eq_div_trace` | `UpperConvergenceRate.lean` |
| **Theorem 16** (Lower convergence-rate bound) | `thm:lowerconvergencerate` | `ae_liminf_logDistRate_ge_of_measurable`, `thm_lower_convergence_rate_ae`, `thm_lower_convergence_rate`, `thm_lower_convergence_rate_le` | `LowerConvergenceRate.lean` |
| Formalization notes counterexamples & non-vacuity | `## Formalization Notes` | `erratum_classT_unrepaired_counterexample`, `erratum_prop_f_norm_and_thm1_unrepaired_counterexample`, `erratum_cor_upper_nonconvergence_counterexample`, `joint_nonvacuity_main_theorems` | `Errata.lean` |
