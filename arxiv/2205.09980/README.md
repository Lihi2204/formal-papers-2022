# Input Estimation from Discrete Workload Observations in a Lévy-Driven Storage System (`arXiv:2205.09980v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dennis Nieman, Michel Mandjes, and Liron Ravner, *"Input estimation from discrete workload observations in a Lévy-driven storage system"* (`arXiv:2205.09980v3`, DOI [`10.1016/j.spl.2024.110250`](https://doi.org/10.1016/j.spl.2024.110250)).

All definitions, intermediate identities, and main theorems (Theorem 4.1 and Theorem 5.1), as well as the Section 6 superposition, compound-Poisson truncation, and resampling variance-reduction analysis, are formalized in full inside `namespace Papers.«arxiv-2205.09980»` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unresolved hypotheses. Source discrepancies and proof/parameter notes are documented with formal disproof theorems and repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Input estimation from discrete workload observations in a L\'evy-driven storage system*
- **Author(s)**: Dennis Nieman, Michel Mandjes, Liron Ravner
- **Copyright**: Copyright © 2022 Dennis Nieman, Michel Mandjes, Liron Ravner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09980 (`arXiv:2205.09980v3`); DOI: https://doi.org/10.1016/j.spl.2024.110250
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Workload reflection (`storageWorkload`), storage Laplace exponent (`subordinatorStorageExponent`) and right-inverse (`laplaceRightInverse`), Kella–Boxma–Mandjes transform (equations (2), (3)), stationary distribution (`stationaryStorageLaw`) and generalized Pollaczek–Khintchine identities (equations (4), (5)), Harris-ergodic skeleton and Poisson-sampled Markov kernels (`storageKernel`, `storageExpKernel`), and the Blumenthal–Getoor index (`blumenthalGetoorIndex`) are built on `Mathlib`, `TauCeti`, and the reusable `PaperLib/Probability/LevyProcess/` modules.
- **Figures**:
  - `plot10.pdf` (Figure 1): illustrative diagram comparing the continuous workload path $V(t)$, grid observations $V(i\Delta)$, and rounded Poisson probes $V_i^\Delta$. No mathematical definition or claim is confined to the figure; the sampling construction is formalized directly in [`Defs.lean`](Papers/arxiv_2205_09980/Defs.lean).
  - Figures 2–5 (inline TikZ plots in `Input_estimation_arxiv.tex`): empirical simulation illustrations for the Section 6 numerical study. All underlying mathematical formulas and properties (Gamma + IG Laplace exponents, compound-Poisson truncation convergence, resampling consistency, and $1/K$ variance reduction) are formalized in [`ResamplingStudy.lean`](Papers/arxiv_2205_09980/ResamplingStudy.lean).

## Module Map

| File | Contents |
| :--- | :--- |
| [`../arxiv-2205.09980.lean`](Papers/arxiv_2205_09980/) | Top-level barrel re-exporting all modules of `Papers.«arxiv-2205.09980»` |
| [`Defs.lean`](Papers/arxiv_2205_09980/Defs.lean) | Storage Laplace exponent `levyExponent`, workload `workload`, Poisson & grid-rounded probe times, estimators `poissonEstimator`, `gridEstimator`, martingale differences `martingaleDiff` / `gridMartingaleDiff`, asymptotic variance `asympVar`, compound-Poisson truncation `compoundTruncMeasure`, `resamplingEstimator` |
| [`ProbingIdentities.lean`](Papers/arxiv_2205_09980/ProbingIdentities.lean) | Exponential-clock kernel Markov law, conditional moment identities (6), unconditional moments, telescoping decomposition (12) |
| [`Consistency.lean`](Papers/arxiv_2205_09980/Consistency.lean) | Bucket-count Borel–Cantelli concentration, discrete PASTA (`ae_tendsto_cesaro_poissonWorkload` & grid counterpart), consistency of `poissonEstimator` and **Theorem 4.1** (`consistent_gridEstimator`) |
| [`AsymptoticVariance.lean`](Papers/arxiv_2205_09980/AsymptoticVariance.lean) | Martingale difference property `condExp_martingaleDiff_history`, predictable quadratic variation ergodicity, exact variance formulas (17) & (11), numerator CLT (13) |
| [`SmallTimeBounds.lean`](Papers/arxiv_2205_09980/SmallTimeBounds.lean) | Small-time $L^1$ Laplace discrepancy `integral_abs_exp_neg_workload_sub_le` and Takács empty-state tail bounds (`probReal_storageWorkload_zero_pos_le_of_finiteIntensity`, `probReal_storageWorkload_zero_pos_le_rpow`) |
| [`GridDiscrepancy.lean`](Papers/arxiv_2205_09980/GridDiscrepancy.lean) | Stationary pair-discrepancy bounds $A(\Delta)$ (`integral_abs_exp_neg_gridWorkload_sub_poissonWorkload_le`) and $B(\Delta)$ (`integral_abs_ind_zero_gridWorkload_sub_poissonWorkload_le`) |
| [`CentralLimit.lean`](Papers/arxiv_2205_09980/CentralLimit.lean) | Remainder $L^1$ telescoping bound (14), denominator convergence (15), **Theorem 5.1** (`clt_gridEstimator`, `clt_gridEstimator_zero`), non-vacuity witness `clt_gamma_witness` |
| [`ResamplingStudy.lean`](Papers/arxiv_2205_09980/ResamplingStudy.lean) | Section 6 Gamma + IG superposition (`gammaAddIGDensity`, `gammaAddIGLevyMeasure`), compound-Poisson truncation $J_\varepsilon$ consistency & CLT (`consistent_and_clt_compoundTrunc`), `resamplingEstimator` consistency & $1/K$ variance reduction, errata disproofs and repairs |
| [Formalization Notes](#formalization-notes) | Collegial log of source discrepancies, formal disproof theorems, and repairs |

Supporting paper-independent probability modules in `PaperLib/Probability/LevyProcess/`:
[`BlumenthalGetoor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/LevyProcess/BlumenthalGetoor.lean), [`StorageWorkload.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/LevyProcess/StorageWorkload.lean), and [`StorageErgodic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/LevyProcess/StorageErgodic.lean).

## Source-to-Lean Correspondence

| Paper Reference | Formalization (`namespace Papers.«arxiv-2205.09980»`) | Notes |
| :--- | :--- | :--- |
| §2 Model (equations (1)–(5)) | `levyExponent`, `levyExponentInv`, `workload` (`Defs.lean`); upstream `StorageWorkload` lemmas | Built on canonical `HasZeroDriftSubordinatorLaw`, `storageWorkload`, `stationaryStorageLaw` |
| §3 Probing identities & estimators (equations (6)–(8)) | `poissonWorkload`, `gridWorkload`, `poissonEstimator`, `gridEstimator` (`Defs.lean`); `condExp_*_poissonWorkload_*`, `integral_exp_neg_poissonWorkload_mul_eq` (`ProbingIdentities.lean`) | Cleared and fractional forms of (6) |
| §4 **Theorem 4.1** (equation (9), PASTA) | `consistent_poissonEstimator`, `consistent_gridEstimator`, `consistency_gamma_witness` (`Consistency.lean`) | Any `ξ, Δ > 0`, `α ≥ 0`, arbitrary a.s. nonnegative initial workload `v₀` |
| §5 Martingale CLT & asymptotic variance (equations (12), (13), (17)) | `gridEstimator_sub_eq`, `sqrt_mul_gridEstimator_sub_eq` (`ProbingIdentities.lean`); `condExp_martingaleDiff_history`, `integral_martingaleDiff_sq_stationary`, `tendstoInDistribution_martingaleDiff_sum` (`AsymptoticVariance.lean`) | Proves (17) & (11) without singularities at `ξ = φ(α)` or `ξ = φ(2α)` |
| §5 Small-time & grid bounds (`A(Δ)`, `B(Δ)`) | `SmallTimeBounds.lean`; `GridDiscrepancy.lean` | Uses Takács integral + `1 - e^{-y} ≤ y^ε` (see [Formalization Notes](#formalization-notes) §1 regarding `Input_estimation_arxiv.tex:405`) |
| §5 **Theorem 5.1** (equations (10), (11), (14), (15)) | `clt_gridEstimator`, `clt_gridEstimator_zero`, `clt_gamma_witness` (`CentralLimit.lean`) | Full statement proved for `β < 1/4`, `γ ∈ (1/(2 - 2√β), 1)`, stationary `v₀` |
| §6 Gamma + IG input, `J_ε`, resampling | `ResamplingStudy.lean` (`levyExponent_gammaAddIG`, `blumenthalGetoorIndex_gammaAddIG`, `tendsto_levyExponent_compoundTruncMeasure`, `consistent_and_clt_compoundTrunc`, `consistent_resamplingEstimator`, `resamplingEstimator_variance_div_eq_of_*`) | Includes formal disproofs & repairs for lines 427 and 445 ([Formalization Notes](#formalization-notes) §§2–3) |

## Formalization Notes

Formalization notes for Dennis Nieman, Michel Mandjes, and Liron Ravner, *"Input estimation from discrete workload observations in a Lévy-driven storage system"*, `arXiv:2205.09980v3`, DOI [`10.1016/j.spl.2024.110250`](https://doi.org/10.1016/j.spl.2024.110250) (`Input_estimation_arxiv.tex`).

All theorems in the paper (including Theorem 4.1 and Theorem 5.1) hold as stated and are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we record three minor discrepancies found in the preprint proof/simulation text, each paired with a formal disproof theorem and a verified repair in `Papers/arxiv-2205.09980/`.

---

### 1. Small-Time Bound Exponent Choice in the Proof of Theorem 5.1 (`Input_estimation_arxiv.tex:405`, `arXiv:2205.09980v3`)

- **Source passage**: In Section 5 (proof of Theorem 5.1), `Input_estimation_arxiv.tex:361` states the Blumenthal–Getoor small-time tail inequality (18) ($\mathbb{P}(J(s) > s^{1/\delta}) \le C s^{1 - \epsilon/\delta}$) under the condition $\delta > \epsilon > \beta$, where $\beta \in [0, 1/4)$ is the Blumenthal–Getoor index of $J$ and $\beta_0 = ((2\gamma - 1)/(2\gamma))^2 \in (\beta, 1)$. At `Input_estimation_arxiv.tex:405`, the text applies (18) with $(\delta, \epsilon) = (\beta_0, \beta_0^2)$.
- **Discrepancy**: Whenever $\beta > 0$ and $\gamma$ is chosen close to the lower endpoint $1/(2 - 2\sqrt{\beta})$, $\beta_0$ is close to $\beta$, so $\beta_0^2 < \beta$ and the condition $\epsilon > \beta$ required by (18) fails.
- **Formal disproof** (standard Lean axioms): `Papers.«arxiv-2205.09980».clt_bg_sq_step_erratum_disproof` (`Papers/arxiv_2205_09980/ResamplingStudy.lean`) exhibits $\beta = 1/9 < 1/4$ and $\gamma = 4/5 \in (3/4, 1) = (1/(2 - 2\sqrt{\beta}), 1)$, for which $\beta_0 = 9/64 \in (\beta, 1)$ yet $\beta_0^2 = 81/4096 < 1/9 = \beta$.
- **Repair**: Theorem 5.1 itself remains completely valid. In `Papers/arxiv_2205_09980/SmallTimeBounds.lean` (`probReal_storageWorkload_zero_pos_le_rpow`) and `Papers/arxiv_2205_09980/CentralLimit.lean` (`clt_gridEstimator`), the small-time bound $B(\Delta) \le C \Delta^{1-\varepsilon}$ is established directly via Takács' integral formula (`probReal_storageWorkload_zero_pos_le_integral_one_sub_exp`) and $1 - e^{-y} \le y^\varepsilon$ for $\varepsilon = (\beta + 1 - 1/(2\gamma))/2 \in (\beta, 1 - 1/(2\gamma))$, yielding the full conclusion of Theorem 5.1 across all $\beta < 1/4$ and $\gamma \in (1/(2 - 2\sqrt{\beta}), 1)$.

---

### 2. Subcriticality Parameter Tuple in Section 6 (`Input_estimation_arxiv.tex:427`, `arXiv:2205.09980v3`)

- **Source passage**: `Input_estimation_arxiv.tex:427` states for the Gamma + inverse Gaussian superposition model: *"The stability condition is $\gamma/\eta + \mu = \mathbb{E}J(1) < 1$, which is fulfilled by our choice $(\gamma,\eta,\mu,\lambda) = (2,5,1,2/5)$."* (In Lean, `gammaAddIGLevyMeasure γ β μ lam` denotes the Gamma rate parameter $\eta$ by `β`.)
- **Discrepancy**: With $(\gamma, \eta, \mu, \lambda) = (2, 5, 1, 2/5)$, the unit input mean is $\gamma/\eta + \mu = 2/5 + 1 = 7/5 = 1.4 > 1$, so the net-input process $J(t) - t$ has positive drift $+0.4$ and violates the subcritical stability assumption $\mathbb{E}[J(1)] < 1$.
- **Formal disproof** (standard Lean axioms): `Papers.«arxiv-2205.09980».resampling_param_erratum_disproof` (`Papers/arxiv_2205_09980/ResamplingStudy.lean`) proves `∫ x in Ioi 0, x ∂(gammaAddIGLevyMeasure 2 5 1 (2/5)) = 7 / 5` and `¬ (∫ x in Ioi 0, x ∂(gammaAddIGLevyMeasure 2 5 1 (2/5)) < 1)`.
- **Repair**: In the `%`-commented drift calculation at `Input_estimation_arxiv.tex:437`, the true net-input drift is given as $-0.2 = -1/5$, confirming that the intended parameter tuple swaps $\mu$ and $\lambda$ to $(\gamma, \eta, \mu, \lambda) = (2, 5, 2/5, 1)$. Under these parameters, `Papers.«arxiv-2205.09980».resampling_param_repaired` proves `∫ x in Ioi 0, x ∂Q_rep = 4 / 5 < 1`, drift `-1 / 5`, Blumenthal–Getoor index `1 / 2`, and almost-sure consistency of `gridEstimator`.

---

### 3. Blumenthal–Getoor Index and CLT Scaling Exponent in Section 6 (`Input_estimation_arxiv.tex:445`, `arXiv:2205.09980v3`)

- **Source context**: In `arXiv:2205.09980v3`, the caption of Figure 2 retains the scaling exponent $\Delta = 4 \cdot 10^{-4} \approx 100^{-1.707}$ ($N\Delta = 100$). The explanatory paragraph at `Input_estimation_arxiv.tex:445`—stating *"The Blumenthal-Getoor index of the input process $J_1(\cdot) + J_2(\cdot)$ is $1/2$. Combined with the above approximation and Theorem 5.1 this gives $\Delta \approx (\xi T)^{1/(2-\sqrt{2})} \approx (\xi T)^{-1.707}$"*—is `%`-commented out in the v3 `.tex` source and does not appear in the compiled preprint.
- **Mathematical observations**:
  1. Theorem 5.1 assumes $\beta < 1/4$ and $\gamma \in (1/(2 - 2\sqrt{\beta}), 1)$. At $\beta = 1/2$, $\beta < 1/4$ does not hold and the scaling interval $(1/(2 - \sqrt{2}), 1)$ is empty because $1/(2 - \sqrt{2}) > 1$.
  2. Numerically, $1/(2 - \sqrt{2}) \approx +1.707 > 0$ has the opposite sign from $-1.707$ (corresponding to $\Delta = n^{-\gamma} \approx (\xi T)^{-\gamma}$).
- **Formal verification** (standard Lean axioms): `Papers.«arxiv-2205.09980».resampling_bg_exponent_erratum_disproof` (`Papers/arxiv_2205_09980/ResamplingStudy.lean`) establishes all parts simultaneously: `blumenthalGetoorIndex Q_rep = 1 / 2`, `¬ (blumenthalGetoorIndex Q_rep < 1 / 4)`, `Set.Ioo (1 / (2 - 2 * √(1 / 2))) 1 = ∅`, `0 < 1 / (2 - √2)`, and `-(1 / (2 - √2)) ∈ Set.Ioo (-1.708) (-1.706)`.
- **Resolution**: As described in Section 6 (`Input_estimation_arxiv.tex:428–432`), the simulated input is the compound-Poisson truncation $J_\varepsilon$ ($\varepsilon = 10^{-5}$), which has finite jump intensity and Blumenthal–Getoor index `0 < 1/4`. For every $\varepsilon > 0$ and every $\gamma \in (1/2, 1)$, both consistency (Theorem 4.1) and the CLT (Theorem 5.1) hold rigorously for $J_\varepsilon$, as proved in `Papers.«arxiv-2205.09980».consistent_and_clt_compoundTrunc`.
