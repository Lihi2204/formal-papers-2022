# On the Specific Relative Entropy Between Martingale Diffusions on the Line

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.03312v2` inside `namespace Papers.arxiv_2207_03312`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Julio Backhoff-Veraguas and Clara Unterberger, *On the specific relative entropy between martingale diffusions on the line*, `arXiv:2207.03312v2` (*Electronic Communications in Probability*, 2023, DOI: https://doi.org/10.1214/23-ecp548).
- **Compiled TeX source**: `Preprint.tex` (`arXiv:2207.03312v2`, updated 2023-09-10).

### 1. Proof-Step Constant in Lemma 1 (`Preprint.tex`, lines 254–265)

In the proof of Lemma 1 (`Preprint.tex`, lines 190–266), the reduced Lamperti drift is $b = -\frac{1}{2}\sigma' \circ g^{-1}$, and lines 254–265 state the lower bound
$$-b' - b^2 = \frac{1}{2}(\sigma \sigma'') \circ g^{-1} - \left(\frac{1}{2}\sigma' \circ g^{-1}\right)^2 \ge -\left(\frac{L\delta}{2} + \frac{L^2}{4}\right)$$
with corresponding constant $C_2 \coloneqq \frac{L\delta}{4} + \frac{L^2}{8}$.

Under Assumption 1 (`Preprint.tex`, lines 106–108), the coefficient $\sigma \colon \mathbb{R} \to \mathbb{R}_+$ is $C^2$ with $\sigma(\cdot) \in (\delta, 1/\delta)$ for $0 < \delta \le 1$ and $\max\{\lVert \sigma' \rVert_\infty, \lVert \sigma'' \rVert_\infty\} < L$. Where $\sigma''(u) < 0$, the product $\sigma(u)\sigma''(u)$ is negative, so bounding it from below requires the upper ellipticity bound $\sigma(u) < 1/\delta$ (matching the upper-bound estimate in Equation (5), lines 209–214) rather than $\delta < \sigma(u)$.

- **Counterexample under Assumption 1**: `Papers.arxiv_2207_03312.exists_counterexample_lemma1_proof_step_delta_mul` (in `Papers/arxiv-2207.03312/TransitionDensity.lean`) verifies that $\sigma(u) = 2 + \cos u$ satisfies Assumption 1 with $(\delta, L) = (1/4, 2)$ (`isBoundedC2Coeff_two_add_cos`), since $\sigma(u) \in [1, 3] \subset (1/4, 4)$, $|\sigma'(u)| = |\sin u| \le 1 < 2$, and $|\sigma''(u)| = |\cos u| \le 1 < 2$. Anchoring at $x = 0$ gives $g^{-1}(0) = 0$, $b(0) = 0$, and $b'(0) = -\frac{1}{2}\sigma(0)\sigma''(0) = \frac{3}{2}$, so
  $$-b'(0) - b(0)^2 = -\frac{3}{2} < -\frac{5}{4} = -\left(\frac{L\delta}{2} + \frac{L^2}{4}\right).$$
- **Resolution in Lean**: Using $\sigma < 1/\delta$ gives the sharp global lower bound
  $$-b' - b^2 \ge -\left(\frac{L}{2\delta} + \frac{L^2}{4}\right)$$
  and $C_2 \coloneqq \frac{L}{4\delta} + \frac{L^2}{8}$ (`Papers.arxiv_2207_03312.densityLowerConst`, `neg_densityLowerConst_le_lampertiPotential`). Because Lemma 1 quantifies existentially over constants $C_1, C_2$ depending only on $\delta$ and $L$, the statement of Lemma 1 (`martingaleTransitionDensity_bounds`, `exists_martingaleTransitionDensity_bounds`) and all subsequent results in `arXiv:2207.03312v2` hold without modification under standard Lean axioms.

## Source & Attribution

- **Title**: *On the specific relative entropy between martingale diffusions on the line*
- **Author(s)**: Julio Backhoff-Veraguas, Clara Unterberger
- **Copyright**: Copyright © 2023 Julio Backhoff-Veraguas, Clara Unterberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03312 (`arXiv:2207.03312v2`); DOI: https://doi.org/10.1214/23-ecp548; *Electronic Communications in Probability* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, regularity assumptions, lemmas, theorems, remarks, corollaries, and propositions in `Preprint.tex` (`arXiv:2207.03312v2`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses:

- **Section 1 & Definition 1** (`Preprint.tex`, ll. 40–70): Canonical Wiener path space `C(unitInterval, ℝ)`, coordinate process `coordProc`, uniform time-grid sub-$\sigma$-algebras `gridSigmaAlg`, restricted relative entropy `gridRelEntr`, and upper, lower, and common specific relative entropies (`upperSpecificRelEntr`, `lowerSpecificRelEntr`, `HasSpecificRelEntr`, `specificRelEntrENNReal`, `specificRelEntr`).
- **SDE Well-Posedness & Assumption 1** (`Preprint.tex`, ll. 88–108): Uniformly elliptic bounded-$C^2$ diffusion regularity (`IsBoundedC2Coeff`, `IsRegDiffCoeffPair`), strong filtered Itô martingale diffusion solutions (`SolvesMartingaleDiffSDE`), strong existence (`solvesMartingaleDiffSDE_canonicalDiffProcess`), pathwise uniqueness on $[0, 1]$, and uniqueness in law (`SolvesMartingaleDiffSDE.processUnitLaw_eq_canonicalDiffLaw`).
- **Lemma 1 & Lemma 2** (`Preprint.tex`, ll. 174–266 & ll. 402–409): Continuous everywhere-positive transition density `martingaleTransitionDensity`, Girsanov–Itô expectation representation (`integral_comp_solvesMartingaleDiffSDE_eq_girsanov`), Markov kernel `withDensity` identification (`diffKernel_eq_withDensity`), global geodesic Gaussian bounds (`martingaleTransitionDensity_bounds`, `exists_martingaleTransitionDensity_bounds`), and global Euclidean Gaussian bounds (`martingaleTransitionDensity_euclidean_bounds`, `exists_martingaleTransitionDensity_euclidean_bounds`).
- **Theorem 1, Equation (1), & Remark 2** (`Preprint.tex`, ll. 112–134 & ll. 272–394): Markov KL chain-rule tensorization on uniform grids, Equation (9) summed squared geodesic increment convergence (`tendsto_half_sum_lampertiDist_sq_solvesMartingaleDiffSDE`, `tendsto_sum_lampertiDist_sq_canonicalDiffLaw`), existence and closed-form representation of $h(\mathbb{Q}^x \mid \mathbb{P}^x)$ (`hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE`, `specificRelEntr_canonicalDiffLaw_eq`), Gantert's Wiener-measure specialization $\eta \equiv 1$ (`specificRelEntr_canonicalDiffLaw_stdWienerMeasure`), and non-Gaussian positivity (`exists_nonconstant_pos_specificRelEntr_stdWienerMeasure`).
- **Corollary 1 & Equation (2)** (`Preprint.tex`, ll. 145–150 & ll. 414–444): Dropped-initial joint Lebesgue density `jointGridDensity` on $\mathbb{R}^k$ (Equation (10)), trimmed sub-$\sigma$-algebra and grid-pushforward log-likelihood ratio identifications (`llr_trim_gridSigmaAlg_ae_eq`, `llr_map_gridEval_ae_eq`), fourth-moment Burkholder–Davis–Gundy increment estimates (`integral_pow_four_sub_solvesMartingaleDiffSDE_le`), $L^2$ series summability (`summable_inv_pow_four_integral_sq_log_jointGridDensity`, `summable_inv_sq_integral_sq_scaled_log_density_ratio`), and almost-sure Cesàro convergence for i.i.d. path samples (`ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE`, `ae_tendsto_cesaro_llr_map_gridEval`, `ae_tendsto_cesaro_llr_trim_gridSigmaAlg`, `ae_tendsto_cesaro_log_jointGridDensity_ratio`), together with a general Kolmogorov strong law for non-identically distributed independent sequences in `PaperLib.Probability.CesaroStrongLaw.KolmogorovSLLN`.
- **Proposition 1 & Equation (3)** (`Preprint.tex`, ll. 158–166 & ll. 446–480): Martingale-increment $L^2$ quadratic-variation error bound (`integral_sq_sum_quadVar_err_canonicalDiffProcess_le`, Footnote 2) and Borel–Cantelli almost-sure dyadic (and general summable-reciprocal-mesh $\sum_k n_k^{-1} < \infty$) pathwise log-likelihood limit against Brownian motion started at $x$ (`ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE`, `ae_tendsto_dyadic_llr_map_gridEval`, `ae_tendsto_dyadic_llr_trim_gridSigmaAlg`, `ae_tendsto_dyadic_log_jointGridDensity_ratio`, `ae_tendsto_subseq_log_jointGridDensity_ratio`, `ae_tendsto_dyadic_llr_stdWienerMeasure`).

See `## Formalization Notes` for a note on the intermediate lower-bound constant $L\delta/4 + L^2/8$ versus $L/(4\delta) + L^2/8$ in the proof of Lemma 1 (`exists_counterexample_lemma1_proof_step_delta_mul`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2207.03312.lean` | Top-level umbrella re-exporting all submodules of `Papers.arxiv_2207_03312`. |
| `Papers/arxiv-2207.03312/Defs.lean` | Wiener path space `C(unitInterval, ℝ)`, `coordProc`, `gridTime`, `gridEval`, `droppedGridEval`, `gridSigmaAlg`, and Definition 1 (`gridRelEntr`, `upperSpecificRelEntr`, `lowerSpecificRelEntr`, `HasSpecificRelEntr`, `specificRelEntr`). |
| `Papers/arxiv-2207.03312/DiffCoeff.lean` | Assumption 1 (`IsBoundedC2Coeff`, `IsRegDiffCoeffPair` and sharpness benchmarks), geodesic distance `lampertiDist`, `SolvesMartingaleDiffSDE`, and `processUnitLaw`. |
| `Papers/arxiv-2207.03312/LampertiFlow.lean` | Lamperti transform and reduced-drift $C^2$/Lipschitz bounds, `lampertiPathFlow`, and `canonicalDiffLaw`. |
| `Papers/arxiv-2207.03312/MarkovSDE.lean` | Canonical strong solution `canonicalDiffProcess`, pathwise uniqueness on $[0, 1]$, and uniqueness in law (`processUnitLaw_eq_canonicalDiffLaw`). |
| `Papers/arxiv-2207.03312/MarkovProperty.lean` | Time-homogeneous Markov kernel `diffKernel` and `compProd` grid factorizations (`canonicalDiffLaw_map_gridPair_eq_compProd`, `canonicalDiffLaw_map_gridPrefix_snoc`, `canonicalDiffLaw_map_droppedPrefix_snoc`). |
| `Papers/arxiv-2207.03312/TransitionDensity.lean` | `martingaleTransitionDensity`, Girsanov–Itô formula (`integral_comp_solvesMartingaleDiffSDE_eq_girsanov`), `diffKernel_eq_withDensity`, Lemma 1 (`martingaleTransitionDensity_bounds`), and Lemma 2 (`martingaleTransitionDensity_euclidean_bounds`). |
| `Papers/arxiv-2207.03312/RiemannianSum.lean` | Telescopic log-ratios, uniform Riemann sums, Equation (9) (`tendsto_half_sum_lampertiDist_sq_solvesMartingaleDiffSDE`), and Remark 2 (`tendsto_sum_lampertiDist_sq_canonicalDiffLaw`). |
| `Papers/arxiv-2207.03312/SpecificRelativeEntropy.lean` | Grid KL tensorization (`toReal_gridRelEntr_canonicalDiffLaw`), Theorem 1 (`hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE`, `specificRelEntr_canonicalDiffLaw_eq`), Gantert's $\eta \equiv 1$ formula (`specificRelEntr_canonicalDiffLaw_stdWienerMeasure`), and non-Gaussian positivity witness. |
| `Papers/arxiv-2207.03312/GridDensity.lean` | Dropped-initial joint Lebesgue density `jointGridDensity` on `Fin k → ℝ`, `canonicalDiffLaw_map_droppedGridEval_eq_withDensity`, and `llr_trim_gridSigmaAlg_ae_eq`. |
| `Papers/arxiv-2207.03312/AlmostSureLimit.lean` | Fourth-moment BDG estimates, $L^2$ log-density summability, Corollary 1 (`ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE`, `ae_tendsto_cesaro_llr_map_gridEval`, `ae_tendsto_cesaro_log_jointGridDensity_ratio`), and non-Gaussian i.i.d. witness. |
| `Papers/arxiv-2207.03312/DyadicAlmostSureLimit.lean` | Martingale $L^2$ quadratic-variation error bound (`integral_sq_sum_quadVar_err_canonicalDiffProcess_le`) and Proposition 1 (`ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE`, `ae_tendsto_dyadic_llr_map_gridEval`, `ae_tendsto_dyadic_llr_trim_gridSigmaAlg`, `ae_tendsto_dyadic_llr_stdWienerMeasure`). |
| `PaperLib/Probability/CesaroStrongLaw/KolmogorovSLLN.lean` | Reusable Kronecker lemma, Kolmogorov maximal inequality, variance series convergence, and Kolmogorov strong law of large numbers (`ProbabilityTheory.ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_sq_div`). |
