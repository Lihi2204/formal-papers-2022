# Detecting Correlated Gaussian Databases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeynep K and Bobak Nazer, *"Detecting Correlated Gaussian Databases"* (`arXiv:2206.12011v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The Lean 4 formalization of Zeynep K and Bobak Nazer, *"Detecting Correlated Gaussian Databases"* (`arXiv:2206.12011v1`), records two compiled-source statement discrepancies under standard Lean axioms, each accompanied by a compiling counterexample satisfying all standing hypotheses of the paper and a formalized repair.

### 1. Open-Interval `\min` in Detection Achievability (`3-Results.tex`, lines 17–21)

- **Compiled statement (`thm:detectionachievable`)**: Line 17 of `3-Results.tex` states the upper bound on `R(\phi_T)` as
  $$\min_{\gamma \in (0, 4\rho^2)} \exp\left(-\frac{d}{2} g_{\mathrm{FA}}(\gamma)\right) + \exp\left(-\frac{d}{2} g_{\mathrm{MD}}(\gamma)\right).$$
- **Note**: For `n = 1`, `d = 2`, and `ρ = 1 / 2` (which satisfy every standing assumption of the paper: `1 ≤ n`, `1 ≤ d`, `0 < |ρ| < 1`), the open interval `(0, 4 ρ ^ 2)` is `(0, 1)`. Throughout `(0, 1)`, the objective satisfies `7 / 4 < thm1Objective 2 (1 / 2) γ`, whereas its right-hand limit as `γ → 0⁺` equals `7 / 4`. Hence the infimum over `(0, 1)` is `7 / 4` and is not attained at any `γ ∈ (0, 1)`.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2206_12011.thm1Objective_gt_seven_fourths` proves `7 / 4 < thm1Objective 2 (1 / 2) γ` for every `γ ∈ Set.Ioo 0 (4 * (1 / 2) ^ 2)`.
  - `Papers.arxiv_2206_12011.tendsto_thm1Objective_nhdsWithin_zero` and `sInf_thm1Objective_counterexample` compute the limit and infimum `7 / 4`.
  - `Papers.arxiv_2206_12011.thm1Objective_no_min_on_open_interval` and `thm1Objective_not_attains_sInf_on_open_interval` prove that no minimum is attained on `(0, 4 * (1 / 2) ^ 2)`.
- **Formalization**: Replace `\min_{\gamma \in (0, 4\rho^2)}` by `\inf_{\gamma \in (0, 4\rho^2)}` (`sInf` over the image of `Set.Ioo 0 (4 * ρ ^ 2)`). This infimum upper bound is proved in `detection_achievability_inf` (`Achievability.lean`), and `sInf_thm1Objective_le_exp` yields the closed-form bound `2 * exp (-d * ρ ^ 2 / 60)`.

### 2. Missing `1 / 2` Factor in the Total-Variation Risk Identity (`5-Converse.tex`, lines 7 and 33)

- **Compiled statement (`eq: risklower`, `eq: risk-truncated`)**: Lines 7 and 33 of `5-Converse.tex` write
  $$1 - R^*_\pi = d_{\mathrm{TV}}(\mathbb{P}_0, \mathbb{P}_1) = \mathbb{E}_0 |L - 1|,$$
  omitting the `1 / 2` factor in the standard $L^1$ total-variation identity $d_{\mathrm{TV}}(P, Q) = \frac{1}{2} \mathbb{E}_Q \lvert \frac{P}{Q} - 1 \rvert$ (which line 9 of `5-Converse.tex` cites immediately afterward).
- **Note**: Because the binary Bayes risk `R^*_\pi` equals `1 - (1 / 2) \mathbb{E}_0 |L - 1|`, the unhalved equality `1 - R^*_\pi = \mathbb{E}_0 |L - 1|` holds only when `\mathbb{E}_0 |L - 1| = 0`, which fails whenever `\rho \neq 0`.
- **Counterexample (`UnconditionalConverse.lean`)**:
  - `Papers.arxiv_2206_12011.one_sub_minimaxBayesDetectionRisk_ne_integral_abs_for_counterexample` proves that at `d = 1`, `n = 1`, `ρ = 1 / 2` (with uniform prior `uniformPermPMF 1`),
    `1 - minimaxBayesDetectionRisk 1 1 (1 / 2) (uniformPermPMF 1) ≠ ∫ p, |bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p - 1| ∂(nullMeasure 1 1)`.
- **Formalization**: The sharp total-variation identities with `1 / 2` are proved in `one_sub_minimaxBayesDetectionRisk_eq` and `one_sub_minimaxBayesDetectionRisk_eq_half_tvDist`, along with the tightened Cauchy–Schwarz bounds `one_sub_minimaxBayesDetectionRisk_le_half_sqrt_second_moment` and `one_sub_minimaxBayesDetectionRisk_le_half_truncated`. Because `1 / 2 ≤ 1` and total variation is nonnegative, the downstream unhalved upper bounds in `eq: risklower`, `eq: risk-truncated`, `lemma: converse-unconditional`, and `thm:detectionconverse` all remain valid verbatim (`minimaxDetectionRisk_ge_one_sub_sqrt_second_moment`, `one_sub_minimaxDetectionRisk_le_truncated`).

## Source & Attribution

- **Title**: *Detecting Correlated Gaussian Databases*
- **Author(s)**: Zeynep K, Bobak Nazer
- **Copyright**: Copyright © 2022 Zeynep K, Bobak Nazer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12011 (`arXiv:2206.12011v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, technical lemma, achievability bound, converse bound, and asymptotic separation in the source archive (`arXiv:2206.12011v1`) is formalized and proved under standard Lean axioms, including the cited external recovery theorems from Dai et al. (2019) (`thm:recoveryachievable` and `thm:recoveryconverse`) and Laurent–Massart (2000) (`laurent-massart`), which are proved directly from first principles rather than axiomatized.

- **Two compiled-source discrepancies** in `arXiv:2206.12011v1` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`:
  1. In `thm:detectionachievable` (`3-Results.tex`), the open-interval `\min_{\gamma \in (0, 4\rho^2)}` is not attained in general and is formalized as the infimum `sInf` (`Errata.lean`, `Achievability.lean`).
  2. In `5-Converse.tex` (lines 7 and 33), the total-variation risk identity omits the factor `1 / 2`, which is restored in the exact identities while showing that the downstream Cauchy–Schwarz lower bounds hold as stated (`UnconditionalConverse.lean`).
- **Strictly stronger converse**: `detection_converse` (`TruncatedConverse.lean`) establishes $R^* \to 1$ under $d_m \ge 1$, $|\rho_m| < 1$, $n_m \to \infty$, and $d_m \sqrt{n_m} \rho_m^2 \to 0$ without needing the paper's auxiliary growth hypothesis $d = \Omega(\ln n)$.
- **Figures**: Figures `fig:H0` and `fig:H1` (`2-Problem.tex`) graphically illustrate the null and alternate generative distributions formalized in `Model.lean`. The numerical PGFPlots figures (`fig:riskvsd`, `fig:riskvsn`, `riskvsdtikzfig.tex`, `riskvsntikzfig.tex`) plot the formulas of Theorems 1–4 at illustrative numerical settings (`R = 0.1`, `n = 10000` / `d = 1000`) and are outside the theorem inventory.

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| `Papers.arxiv_2206_12011` | Root umbrella exporting all 14 modules |
| [`Model.lean`](Papers/arxiv_2206_12011/Model.lean) | Gaussian database generative model (`H_0`, `H_1`), likelihood ratios, Radon–Nikodym densities, detection risk `R(\phi)`, minimax risk `R^*`, Bayes risk `R^*_\pi`, sum-of-inner-products threshold test `\phi_{T,t}`, permutation decoders, recovery error `P^*_{\mathrm{err}}` (`2-Problem.tex`, `3-Results.tex`) |
| [`Inequalities.lean`](Papers/arxiv_2206_12011/Inequalities.lean) | Convex log-quadratic minimization (`lemma: minimize-g`), radical bounds (`lemma: ach-f-lemma`, `lemma: ach-f-func`, `lemma: ineq_sqrt`) (`app-Ineqs.tex`) |
| [`Errata.lean`](Papers/arxiv_2206_12011/Errata.lean) | Counterexample (`n = 1`, `d = 2`, `ρ = 1 / 2`) to `\min` attainment in `thm:detectionachievable` and repaired infimum bound (`3-Results.tex`) |
| [`GaussianChaos.lean`](Papers/arxiv_2206_12011/GaussianChaos.lean) | `IsSubexponential` (`def: subexp`), `laurent_massart`, `gaussian_chaos`, `gaussian_mgf`, `gaussian_mgf_two` (`app-Converse.tex`, Section A.1) |
| [`CycleDeterminant.lean`](Papers/arxiv_2206_12011/CycleDeterminant.lean) | Trigonometric product identity, circulant precision matrix determinant, and Hellinger cycle affinity bound (`lemma: cycle-exp`, `thm:recoveryachievable`) |
| [`CycleExpectation.lean`](Papers/arxiv_2206_12011/CycleExpectation.lean) | Cycle factorization of `L_\sigma L_1`, exact null expectation `(1 - ρ^{2|C|})^{-d}`, binomial & uniform fixed-point bounds (`app-Converse.tex`, Section A.2) |
| [`Achievability.lean`](Papers/arxiv_2206_12011/Achievability.lean) | MGF of `T` (`lemma: mgf-T`), Chernoff bounds, pointwise/infimum/exponential risk upper bounds, and asymptotic detection achievability (`thm:detectionachievable`, `4-Ach.tex`) |
| [`UnconditionalConverse.lean`](Papers/arxiv_2206_12011/UnconditionalConverse.lean) | Exact total-variation Bayes risk identity (`1/2` factor + counterexample to unhalved formula), Ingster–Suslina method (`lemma: ingster-suslina`), and unconditional converse (`lemma: converse-unconditional`, `5-Converse.tex`) |
| [`TruncatedFirstMoment.lean`](Papers/arxiv_2206_12011/TruncatedFirstMoment.lean) | Fixed-point truncation event `\Gamma_\sigma`, truncated likelihood ratio `\tilde{L}`, and first-moment convergence (`lemma: truncated-first`, `app: truncated-first`) |
| [`TruncatedConverse.lean`](Papers/arxiv_2206_12011/TruncatedConverse.lean) | Cycle-split truncated second-moment bound (`lemma: truncated-second`, `app: truncated-second`) and asymptotic detection converse `detection_converse` (`thm:detectionconverse`) |
| [`Recovery.lean`](Papers/arxiv_2206_12011/Recovery.lean) | Canonical measurable ML decoder `mlDecoder`, geometric sum/closed-form error bounds, and asymptotic vanishing (`thm:recoveryachievable`) |
| [`SwapBounds.lean`](Papers/arxiv_2206_12011/SwapBounds.lean) | Reduction of `P^*_{\mathrm{err}}` to transposition events, independent row-pair factorization, and single-pair swap lower bound (`thm:recoveryconverse`) |
| [`SwapOverlap.lean`](Papers/arxiv_2206_12011/SwapOverlap.lean) | Three-pair Gaussian Chernoff upper bound `overlap_swap_prob_le` for overlapping transpositions (`thm:recoveryconverse`) |
| [`RecoveryConverse.lean`](Papers/arxiv_2206_12011/RecoveryConverse.lean) | All-pairs second-moment recovery converse (`recovery_converse`, `recovery_converse_tendsto`), decoder-to-detector test (`decoderStatistic`, `decoderDetectionTest`), and separation `detection_easier_than_recovery` (`3-Results.tex`) |

## Key Formalized Theorems

- **Detection Achievability (`thm:detectionachievable`)**: `detection_achievability_inf`, `detection_achievability_exp`, `minimax_detection_achievability_exp`, and `minimax_detection_achievability_vanish` (`Achievability.lean`).
- **Detection Converse (`thm:detectionconverse`)**: `unconditional_detection_converse` (`UnconditionalConverse.lean`), `truncated_first_moment_le` (`TruncatedFirstMoment.lean`), `truncated_second_moment_le`, and `detection_converse` (`TruncatedConverse.lean`).
- **Recovery Achievability (`thm:recoveryachievable`)**: `recovery_achievability`, `minimax_recovery_achievability`, and `minimax_recovery_achievability_tendsto` (`Recovery.lean`).
- **Recovery Converse (`thm:recoveryconverse`)**: `recovery_converse_nonasymptotic`, `recovery_converse`, `recovery_converse_exists_eps`, and `recovery_converse_tendsto` (`RecoveryConverse.lean`).
- **Detection vs. Recovery Separation**: `missedDetectionProb_decoderDetectionTest_le` and `detection_easier_than_recovery` (`RecoveryConverse.lean`).
