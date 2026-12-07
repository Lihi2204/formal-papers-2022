# Multiarmed Bandits Problem Under the Mean-Variance Setting

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hongda Hu, Arthur Charpentier, Mario Ghossoub, and Alexander Schied, *The Multi-Armed Bandit Problem Under the Mean-Variance Setting* (`arXiv:2212.09192v4`; `main.tex`, manuscript dated May 2, 2024; first version December 18, 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below refer strictly to the compiled text before `\end{document}` in `main.tex` (`arXiv:2212.09192v4`; manuscript dated May 2, 2024; first version December 18, 2022). Every entry includes a compiling Lean counterexample on genuine sub-Gaussian, Gaussian, or discrete probability spaces in [`WitnessesAndErrata.lean`](Papers/arxiv_2212_09192/WitnessesAndErrata.lean) satisfying all standing assumptions of the paper, together with the amended theorem proved in [`Concentration.lean`](Papers/arxiv_2212_09192/Concentration.lean) or [`AlgorithmAndRegret.lean`](Papers/arxiv_2212_09192/AlgorithmAndRegret.lean).

### 1. Omitted `(1 - ρ)θ²x` Term in the Piecewise Formula for `φ(x)`

- **Source location**: Remark 3.2 (Section 3.1, `main.tex` lines 367–371).
- **Note**: Line 285 defines $\varphi(x) := 32(1-\rho)\theta^2 \max(\sqrt{x/2}, x) + (1-\rho)\theta^2 x + \rho\theta\sqrt{x}$. However, the piecewise expression printed at line 370 for $x \in [1/2, \infty)$ writes $32(1-\rho)\theta^2 x + \rho\theta\sqrt{x}$, omitting $(1-\rho)\theta^2 x$. This introduces a downward jump discontinuity of $\frac{1}{2}(1-\rho)\theta^2$ at $x = 1/2$ and understates $\varphi(x)$ for $x \ge 1/2$.
- **Lean counterexample**: `erratum_phi_remark_discontinuous` in `WitnessesAndErrata.lean` shows `phiPaperRemark 0 1 1 = 32 < 33 = phi 0 1 1`.
- **Amended formalization**: `phi_eq_of_half_le` in `Concentration.lean` proves `phi ρ θ x = 33 * (1 - ρ) * θ ^ 2 * x + ρ * θ * Real.sqrt x` for `1 / 2 ≤ x`.

### 2. Switching Threshold, `ρ = 1` Singularity, and Missing `(1 - ρ)` in `φ⁻¹`

- **Source location**: Theorem 3.1 (`main.tex` lines 343–349) and Lemma 5.4 (Section 5.2, `main.tex` lines 995–1000).
- **Note**:
  1. Evaluating the exact definition of $\varphi(x)$ (line 285) at $x = 1/2$ gives $\varphi(1/2) = \frac{33}{2}(1-\rho)\theta^2 + \frac{\sqrt{2}}{2}\rho\theta$. Both Theorem 3.1 and Lemma 5.4 instead use the switching threshold $\frac{17}{2}(1-\rho)\theta^2 + \frac{\sqrt{2}}{2}\rho\theta$ (or $\frac{17}{2}\theta^2 + \frac{\sqrt{2}}{2}\rho\theta$), so for intermediate inputs the second branch returns a value below $1/2$ that is not a right inverse to $\varphi$.
  2. Both formulas divide by $2(1-\rho)\theta^2$ and $66(1-\rho)\theta^2$ without handling $\rho = 1$, where the denominator vanishes and the printed expression collapses to $0$ instead of $(y/\theta)^2$.
  3. Lemma 5.4 (lines 997–998) additionally omits the $(1 - \rho)$ factors inside $\varphi^{-1}$.
- **Lean counterexample**: `erratum_phiInv_threshold` in `WitnessesAndErrata.lean` verifies `10 < phi 0 1 (phiInvPaper 0 1 10)` and `phiInvPaper 1 1 1 = 0` (`phi 1 1 0 ≠ 1`).
- **Amended formalization**: `phiInv`, `phiInv_one`, `phi_phiInv`, and `phiInv_phi` in `Concentration.lean`.

### 3. Omitted `(1 - ρ)` Factor in Theorem 3.1's Gap Definition `Δ_i`

- **Source location**: Theorem 3.1 (`main.tex` line 341).
- **Note**: Line 341 writes $\Delta_i := (\sigma_i^2 - \sigma_{i_0^\rho}^2) - \rho(\mu_i - \mu_{i_0^\rho})$, omitting the factor $(1 - \rho)$ in front of $(\sigma_i^2 - \sigma_{i_0^\rho}^2)$ (contrast line 984, where $\Delta_i = (1-\rho)(\sigma_i^2 - \sigma_{i_0^\rho}^2) - \rho(\mu_i - \mu_{i_0^\rho}) = \mathrm{MV}^\rho_i - \mathrm{MV}^\rho_{i_0^\rho}$). Without $(1-\rho)$, a strictly suboptimal arm can receive a negative $\Delta_i$ and even a negative factor $\Delta_i + 2\Gamma_{i,\max}^2 < 0$.
- **Lean counterexample**: `erratum_thm1_gap_missing_one_sub_rho` in `WitnessesAndErrata.lean` exhibits two independent non-degenerate Gaussian arms (`N(2, 11)` and `N(0, 1)` at `ρ = 9/10`, `θ = 4`) where arm `1` is strictly suboptimal (`armGap = 4/5`), yet the printed formula evaluates to `-41/5` with `printedGap + 2 * maxMeanDiff^2 = -1/5 < 0`.
- **Amended formalization**: `armGap` and `thm1_expected_regret_bound` use the true mean-variance gap `armMeanVar X P ρ i - optMeanVar X P ρ`.

### 4. Omitted `(1 - ρ)` Factors and `δ` vs. `2δ` Tail Bound in Lemma 5.3

- **Source location**: Lemma 5.3 (Section 5.1, `main.tex` lines 943–969).
- **Note**:
  1. Line 950 defines $\varphi(x) := 32\theta^2\max(\sqrt{x/2}, x) + \theta^2 x + \rho\theta\sqrt{x}/(1-\rho)$, omitting $(1-\rho)$ on the variance terms and dividing the mean term by $1-\rho$. This disagrees with line 285 whenever $\rho \neq 0$ and introduces division by zero at $\rho = 1$.
  2. Line 968 writes $\mathbb{P}[A_n^c] + \mathbb{P}[B_n^c] \le \delta$ when each event has failure probability at most $\delta$ (line 958), so the union bound gives failure probability at most $2\delta$ (matching Lemma 5.5 at line 1092).
- **Lean counterexample**: `erratum_lem11_missing_one_sub_rho` in `WitnessesAndErrata.lean` verifies `phi (1 / 2) 1 1 = 17 ≠ 34 = phiPaperProof (1 / 2) 1 1` and `phi 1 1 1 ≠ phiPaperProof 1 1 1`.
- **Amended formalization**: `lem11_sampleMeanVar_concentration`, `lem11_sampleMeanVar_concentration_lt`, and `lem11_sampleMeanVar_concentration_good` in `Concentration.lean`.

### 5. Non-Concavity of `φ` in the Proof of Theorem 3.2

- **Source location**: Proof of Theorem 3.2 (Section 5.2, `main.tex` lines 1120–1126).
- **Note**: Line 1126 applies Jensen's inequality for concave functions to $\varphi(x) = 32(1-\rho)\theta^2 \max(\sqrt{x/2}, x) + (1-\rho)\theta^2 x + \rho\theta\sqrt{x}$. At $x = 1/2$, the left slope of $\max(\sqrt{x/2}, x)$ is $1/2$ while the right slope is $1$, so $\varphi$ is not concave across $x = 1/2$ when $\rho < 1$ and $\theta > 0$.
- **Lean counterexample**: `erratum_varphi_not_concave` in `WitnessesAndErrata.lean` proves `phi 0 1 ((1 / 100 + 10) / 2) < (phi 0 1 (1 / 100) + phi 0 1 10) / 2`.
- **Amended formalization**: `Concentration.lean` introduces the concave majorant `phiConcaveBound` (replacing `max (√(x/2)) x` by `√(x/2) + x`), proving `phi_le_phiConcaveBound` and the weighted Jensen bound `sum_mul_phiConcaveBound_div_le`.

### 6. Multiple Optimal Arms with Distinct Means in Eq. (24), Theorem 3.1, Theorem 3.2, and Consistency

- **Source location**: Eq. (24) (Section 5.2, `main.tex` line 982), Theorem 3.1 (`main.tex` line 339), Remark 3.1 (Eq. (14), `main.tex` line 358), and Theorem 3.2 (`main.tex` lines 380–385).
- **Note**: When $\mathcal{A}^0 = \argmin_{i} \mathrm{MV}^\rho_i$ contains two optimal arms $i, j$ with $\mu_i \neq \mu_j$, alternating or splitting pulls between them generates a positive between-arm mean variance proportional to $(1-\rho)(\mu_i - \mu_j)^2$. Even when `suboptArms` is empty, expected and high-probability learning regret can therefore exceed the stated upper bounds (which assign zero weight to $\mathcal{A}^0$).
- **Lean counterexample**: `erratum_thm1_multiple_optimal_arms` in `WitnessesAndErrata.lean` constructs independent Gaussian arms `N(0, 1)` and `N(100, 1)` (`ρ = 0, θ = 1, n = 2`), where both arms are optimal (`suboptArms = ∅`), the stated upper bound evaluates to `5`, and `ralcbPolicy 2 0 1` incurs expected regret `4999 / 2 > 5`.
- **Amended formalization**: `eq10_expected_regret_bound`, `thm1_expected_regret_bound`, `thm1_tendsto_expected_regret_zero`, `thm1_tendsto_expected_policyMeanVar`, `thm2_goodEvent_regret_bound`, `thm2_goodEvent_regret_bound_ralcb`, and `thm2_repaired_high_prob_regret_bound` in `AlgorithmAndRegret.lean` add the equal-optimal-arm-mean hypothesis `hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j`.

### 7. Arm Dependence Under the Per-Pull Observation Model in Eq. (24) and Theorem 3.1

- **Source location**: Eq. (24) (Section 5.2, `main.tex` lines 980–985) and Theorem 3.1 (`main.tex` line 339).
- **Note**: Section 2 (`main.tex` lines 222–224) specifies that the reward vectors $\mathbf{X}_t = (X^1_t, \dots, X^K_t)$ are i.i.d. across $t$ while potentially dependent across $i$ for fixed $t$, and the learner receives $X^{\pi_t}_{T_{\pi_t, t}}$ upon pulling arm $\pi_t$. Because the choice $\pi_t$ may depend on $X^j_1$ from a different arm $j \neq \pi_t$ observed earlier, $X^{\pi_t}_{T_{\pi_t, t}}$ can correlate with $\pi_t$ even on arm $\pi_t$'s first pull, violating the martingale identity $\mathbb{E}[X^{\pi_t}_{T_{\pi_t,t}} - \mu_{\pi_t} \mid \mathcal{F}_{t-1}] = 0$ used to derive Eq. (24) (line 985 states that Eq. (24) holds for all policies without arm independence).
- **Lean counterexample**: `erratum_eq10_dependent_per_pull` in `WitnessesAndErrata.lean` constructs a two-arm dependent Rademacher bandit with `optArms = {0}`, `ρ = 1`, `n = 2`, and causal policy `rademacherDecisionPolicy`, whose expected regret `c / 4 + ε / 4` strictly exceeds the unguarded Eq. (24) upper bound.
- **Amended formalization**: `eq10_expected_regret_bound`, `thm1_expected_regret_bound`, `thm1_tendsto_expected_regret_zero`, and `thm1_tendsto_expected_policyMeanVar` require `IsIndependentArms X P`. In contrast, `lem4_expected_pulls_bound`, `lem4_pullCount_tail_bound`, `thm2_goodEvent_regret_bound_ralcb`, and `thm2_repaired_high_prob_regret_bound` depend only on single-arm sample paths and union bounds, and hold without `IsIndependentArms`.

### 8. High-Probability Regret Bound and Tail Probability in Theorem 3.2

- **Source location**: Theorem 3.2 (`main.tex` lines 380–385) and its proof (Section 5.2, `main.tex` lines 1106–1135).
- **Note**:
  1. Line 383 prints $\varphi(8K\log(n)/n)/\theta + 16\sqrt{2} K\theta \log(n)/n$. Dividing $\varphi$ by $\theta$ is dimensionally inconsistent when $\rho < 1$ (since variance terms scale as $\theta^2$, not $\theta$), and the empirical mean-dispersion term misses a factor of $\theta$ from squaring $\theta\sqrt{8\log(n)/T_{i,n}}$ in line 1117 (replaced in `AlgorithmAndRegret.lean` by `phiConcaveBound ρ θ (8K log(n)/n) + 64 K θ^2 log(n)/n`).
  2. The confidence level $1 - K/n^3$ (lines 381, 1111, 1126, 1134) omits two terms: applying Lemma 5.1 and Lemma 5.2 across $K$ arms and $1 \le s \le n$ with $\delta = 2/n^4$ incurs union-bound failure probability $4K/n^3$ (`measureReal_compl_goodEvent_le`), and bounding suboptimal arm pulls $T_{i,n}$ on $\mathcal{E}_n$ does not follow deterministically from Lemma 5.4 (because $\varphi(8\log n / h) - \varphi(8\log(t+1)/h)$ remains positive for $t + 1 < n$), requiring a high-probability pull-count tail bound such as `lem4_pullCount_tail_bound` (incurring $8|\mathcal{A}\setminus\mathcal{A}^0|/t_0$).
  3. As in Note 6, `thm2_goodEvent_regret_bound`, `thm2_goodEvent_regret_bound_ralcb`, and `thm2_repaired_high_prob_regret_bound` also require the equal-optimal-arm-mean hypothesis `hOptMean` (`∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j`), as well as the horizon conditions `K ≤ n` and `2 ≤ n` (while holding without `IsIndependentArms`).
- **Lean counterexample**: `erratum_thm2_div_theta_counterexample` in `WitnessesAndErrata.lean` constructs an independent two-arm symmetric three-point bandit on `{-θ, 0, θ}` (`θ = 1000, K = 2, ρ = 0, n = 3`), where both optimal arms share mean `0` (`suboptArms = ∅`), yet the event `learningRegret ≤ paperThm2RHS` has probability at most `29 / 32 < 25 / 27 = 1 - 2 / 3^3`.
- **Amended formalization**: `measureReal_compl_goodEvent_le` (`Concentration.lean`), `thm2_goodEvent_regret_bound`, `thm2_goodEvent_regret_bound_ralcb`, and `thm2_repaired_high_prob_regret_bound` (`AlgorithmAndRegret.lean`).

## Source & Attribution

- **Title**: *Multiarmed Bandits Problem Under the Mean-Variance Setting* (manuscript title in `main.tex`: *The Multi-Armed Bandit Problem Under the Mean-Variance Setting*)
- **Author(s)**: Hongda Hu, Arthur Charpentier, Mario Ghossoub, Alexander Schied
- **Copyright**: Copyright © 2022 Hongda Hu, Arthur Charpentier, Mario Ghossoub, Alexander Schied (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09192 (`arXiv:2212.09192v4`, manuscript dated May 2, 2024; first version December 18, 2022); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered mathematics**:
  - **Problem formulation (Section 2)**: sub-Gaussian random variables (`IsSubGaussianWith`), optimal common sub-Gaussianity parameter `θ*` (`optimalSubGaussianParam`), i.i.d. multi-armed bandit reward vectors with potentially dependent arms (`IsIIDBanditRewards`) and optional arm independence (`IsIndependentArms`), mean-variance objective `MV^ρ`, empirical sample/policy mean-variance statistics, causal policies (`CausalPolicy`), per-pull observation history (`armHistory`, `obsReward`), learning regret `learningRegret`, and martingale orthogonality identities under independent arms.
  - **Algorithms & concentration (Sections 3, 4, 5.1)**: RALCB and MVLCB confidence indices and measurable causal policies (`ralcbPolicy`, `mvlcbPolicy`), exploration function `phi` and exact piecewise inverse `phiInv`, concave majorant `phiConcaveBound`, sample-mean concentration (`lem7_sampleMean_concentration`, Lemma 5.1), sample-variance sub-exponential/Hanson–Wright concentration (`lem8_sampleVar_concentration`, Lemma 5.2), sample mean-variance concentration (`lem11_sampleMeanVar_concentration`, Lemma 5.3), and uniform concentration (`lem11_2_uniform_sampleMeanVar_concentration`, Lemma 5.5).
  - **Regret bounds & consistency (Sections 3.1, 5.2)**: deterministic regret decomposition (`eq7_regret_decomposition`), expected regret decomposition (`eq10_expected_regret_bound`, Eq. (24)), expected and tail bounds on suboptimal arm pulls without arm independence (`lem4_expected_pulls_bound`, `lem4_pullCount_tail_bound`, Lemma 5.4), finite-time expected regret upper bound (`thm1_expected_regret_bound`, Theorem 3.1), monotonicity in `θ` (`thm1_expected_regret_mono_theta`, Remark 3.2), asymptotic convergence of expected regret and empirical mean-variance (`thm1_tendsto_expected_regret_zero`, `thm1_tendsto_expected_policyMeanVar`, Remark 3.1), and repaired high-probability finite-time regret bound (`thm2_repaired_high_prob_regret_bound`, Theorem 3.2) without requiring arm independence.
  - **Multiple-arm transformations (Section 3.1.2)**: sub-Gaussian closure under convex combinations (`prop_convexComb_subGaussian`, `convexCombFin_isSubGaussianWith`, Proposition 3.1), linear weight-matrix bandit transformations (`transformedBanditRewards`), and the 3-arm pairwise averaging matrix (`examplePairMatrix`, Example 3.1).
  - **Witnesses & counterexamples**: non-degenerate 2-arm independent Gaussian and 3-arm correlated transformed Gaussian witnesses (`witness2_*`, `witness3_*`), plus compiling counterexamples (`erratum_*`) for all eight discrepancies documented in `## Formalization Notes`.
- **Explicit boundaries & repairs**:
  - Several statements in the compiled TeX require amended constants, domain guards, or additional hypotheses for mathematical soundness (detailed in `## Formalization Notes`): in particular, `eq10_expected_regret_bound` and `thm1_expected_regret_bound` explicitly assume `IsIndependentArms X P` and equal true means across `optArms X P ρ`, and `thm2_goodEvent_regret_bound`, `thm2_goodEvent_regret_bound_ralcb`, and `thm2_repaired_high_prob_regret_bound` also require the equal-optimal-arm-mean hypothesis `hOptMean` (as well as `K ≤ n` and `2 ≤ n`), while replacing `φ(8K log(n)/n)/θ` with `phiConcaveBound ρ θ (8K log(n)/n) + 64 K θ^2 log(n)/n` and `1 - K/n^3` with `1 - 4K/n^3 - 8|A \ A^0|/t₀` (without requiring `IsIndependentArms`).
  - Section 4's synthetic Monte Carlo simulation curves (Figures 2–11), the Section 3.1.2 simulation plot (Figure 1), and the empirical S&P 500 stock and ETF backtests (Figures 12–13, Tables 1–2) are empirical numerical evaluations rather than formal mathematical theorems and are not formalized as Lean theorems (while the rescaled risk-aversion equivalence `mvTilde`, `mvlcbPolicy`, and a theoretical 3-arm correlated Gaussian `examplePairMatrix` instantiation are formalized).

## Modules

| Module | Contents |
|:--- |:--- |
| [`Setup.lean`](Papers/arxiv_2212_09192/Setup.lean) | Sub-Gaussianity interface, `optimalSubGaussianParam`, bandit model predicates, mean-variance risk objectives, empirical sample/policy statistics, `CausalPolicy`, per-pull history, martingale orthogonality. |
| [`Concentration.lean`](Papers/arxiv_2212_09192/Concentration.lean) | `phi`, exact inverse `phiInv`, `phiConcaveBound`, concentration inequalities (Lemmas 5.1–5.3 and 5.5), `goodEvent`, convex-combination sub-Gaussianity (Proposition 3.1), `transformedBanditRewards`, `examplePairMatrix`. |
| [`AlgorithmAndRegret.lean`](Papers/arxiv_2212_09192/AlgorithmAndRegret.lean) | History statistics, `finArgmin`, `ralcbPolicy`, `mvlcbPolicy`, regret decompositions (Section 5.2, including Eq. (24)), suboptimal pull bounds (Lemma 5.4 and tail bound), Theorem 3.1, consistency (Remark 3.1), repaired Theorem 3.2. |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2212_09192/WitnessesAndErrata.lean) | Infinite product Gaussian bandit model, `K = 2` independent and `K = 3` correlated transformed witnesses, and eight compiling counterexamples (`erratum_*`). |
| [`../arxiv_2212_09192.lean`](Papers/arxiv_2212_09192/) | Top-level umbrella module re-exporting all formalization modules. |

## Source-to-Lean Correspondence

| Source location (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Eq. (1) (L217), Eq. (6) (L267), Eq. (7) (`θ*`, L273) | `IsSubGaussianWith`, `optimalSubGaussianParam`, `isSubGaussianWith_optimalSubGaussianParam` | Faithful |
| Section 2 bandit & policy setup (L222–249), Eqs. (2)–(5) | `IsIIDBanditRewards`, `IsIndependentArms`, `CausalPolicy`, `armHistory`, `obsReward`, `meanVar`, `armMeanVar`, `optArms`, `policyMeanVar`, `learningRegret` | Faithful |
| Remark 2.1 (L251–257) | `meanVar_one`, `meanVar_zero` | Faithful |
| Section 3 Eqs. (8)–(10), `φ`, Algorithm 1 (RALCB, L277–325) | `sampleMean`, `sampleVar`, `sampleMeanVar`, `phi`, `ralcbScore`, `ralcbPolicy`, `armSeq_ralcbPolicy_lt`, `pullCount_ralcbPolicy_ge_one` | Faithful |
| Theorem 3.1 / Eq. (13) (L336–351) | `thm1_expected_regret_bound` | Repaired (see `## Formalization Notes`) |
| Remark 3.1 (Consistency), Eqs. (14)–(15) (L355–365) | `thm1_tendsto_expected_regret_zero`, `thm1_tendsto_expected_policyMeanVar` | Repaired (see `## Formalization Notes`) |
| Remark 3.2 (`φ` & `θ` monotonicity, L367–376) | `phi_eq_of_lt_half`, `phi_eq_of_half_le`, `phi_mono_theta`, `phiInv_antitone_theta`, `thm1_expected_regret_mono_theta` | Repaired (see `## Formalization Notes`) |
| Theorem 3.2 / Eq. (16) (L380–385) | `thm2_repaired_high_prob_regret_bound`, `thm2_goodEvent_regret_bound_ralcb` | Repaired (see `## Formalization Notes`) |
| Remark 3.3 (`ρ = 1, 0` special cases, L388–395) | `ralcbScore_one`, `ralcbScore_zero` | Faithful |
| Section 3.1.2 multiple-arm transformation, Example 3.1, Proposition 3.1 (L397–447) | `transformedBanditRewards`, `examplePairMatrix`, `prop_convexComb_subGaussian`, `isSubGaussianWith_examplePairMatrix` | Faithful (generalized to finite `Fin K`) |
| Section 4 `mvTilde` & Algorithm 2 (`MVLCB`, L471–502) | `mvTilde`, `meanVar_eq_mul_mvTilde`, `mvlcbScore`, `mvlcbPolicy` | Faithful |
| Lemma 5.1 / Eq. (17) (Section 5.1, L887–893) | `lem7_sampleMean_concentration`, `lem7_sampleMean_concentration_lt`, `lem7_sampleMean_concentration_good` | Faithful |
| Lemma 5.2 / Eq. (18) (Section 5.1, L907–912) | `lem8_sampleVar_concentration`, `lem8_sampleVar_concentration_lt`, `lem8_sampleVar_concentration_good` | Faithful |
| Lemma 5.3 / Eq. (22) (Section 5.1, L943–952) | `lem11_sampleMeanVar_concentration`, `lem11_sampleMeanVar_concentration_lt`, `lem11_sampleMeanVar_concentration_good` | Repaired (see `## Formalization Notes`) |
| Section 5.2 deterministic regret decomposition (L974–976) | `eq7_regret_decomposition` | Faithful |
| Section 5.2 Eq. (24) (L980–985) | `eq10_expected_regret_bound` | Repaired (see `## Formalization Notes`) |
| Lemma 5.4 (Section 5.2, L988–1002) | `lem4_expected_pulls_bound`, `lem4_pullCount_tail_bound` | Repaired `φ⁻¹` (see `## Formalization Notes`) |
| Lemma 5.5 (Section 5.2, L1061–1066) | `lem11_2_uniform_sampleMeanVar_concentration`, `lem11_2_uniform_sampleMeanVar_concentration_lt` | Faithful (extends to `θ ≥ 0` on strict tail) |
| Event `E_t` & proof of Theorem 3.2 (Section 5.2, L1099–1135) | `goodEvent`, `measureReal_compl_goodEvent_le`, `goodEvent_measure_ge`, `thm2_goodEvent_regret_bound` | Repaired (see `## Formalization Notes`) |
