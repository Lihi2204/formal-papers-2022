# Formalization of `arXiv:2211.10835v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source of
Ionuț-Gabriel Farcaș, Benjamin Peherstorfer, Frank Jenko, Tobias Neckel, and Hans-Joachim Bungartz,
*Context-aware learning of hierarchies of low-fidelity models for multi-fidelity uncertainty
quantification* (`arXiv:2211.10835v1`, submitted 2022-11-19), and the Lean 4 formalization in
`Papers/arxiv_2211_10835/`.

### 1. Summation Index Typo in Remaining Budget $p_{k-1}$ (Eq. (3.12), affecting Lemma 1)

- **Source location**: Section 3.3, Eq. (3.12) (defining $p_{k-1}$ and $\kappa_{k-1}$) and Lemma 1
  (together with its proof display).
- **Note**: Eq. (3.12) prints the remaining sampling budget prior to adding the $k$th
  low-fidelity model as
  $$p_{k-1} = p - \sum_{j = 1}^{k-1} n_k,$$
  with summand $n_k$ rather than $n_j$ (and the proof of Lemma 1 similarly writes
  $p - \sum_{j=0}^{k} n_j$ with the convention $n_0 = 0$). Whenever $k \ge 2$ and $n_1 \ne n_2$,
  the literal expression $p - \sum_{j=1}^{k-1} n_k = p - (k - 1) n_k$ differs from the true
  remaining budget $p - \sum_{j=1}^{k-1} n_j$ after training the first $k - 1$ models. In
  particular, when $p - \sum_{j=1}^{k-1} n_j - n_k > 0$ holds with $n_k$ large enough that
  $p - k n_k < 0$, the printed denominator $p_{k-1} - n_k$ becomes negative and the stated upper
  bound in Lemma 1 fails.
- **Counterexample and formalization**:
  - `Papers.arxiv_2211_10835.counterexample_lemma1_pk_index_typo` (`MultiModel.lean`) constructs an
    explicit $k = 2$ instance with $p = 15$, $n_1 = 1$, $n_2 = 10$, $\sigma_0 = 1$,
    $w_1(1) = 1/2$, $w_2(x) = x / 40$, and $\rho_2(x) = 1 - e^{-x}$ satisfying every hypothesis of
    Lemma 1 (`0 < p - (n_1 + n_2) = 4` and `0 < caMFMCMSE`), for which the literal printed
    expression yields $(p - n_2) - n_2 = -5 < 0$ and a strictly negative upper bound strictly less
    than `caMFMCMSE`.
  - `Papers.arxiv_2211_10835.caMFMCRemainingBudget` defines $p_m = p - \sum_{j=1}^m n_j$ and
    `Papers.arxiv_2211_10835.lm_BoundMSEMulti` proves the sharp bound of Lemma 1 under this
    amended definition.

### 2. Second-Derivative Positivity vs. Strict Convexity (Remark 1 following Proposition 1)

- **Source location**: Section 3.2, Remark 1 immediately following Proposition 1.
- **Note**: Remark 1 states that the second-derivative positivity condition of Proposition 1,
  $$c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0 \quad \text{on } [1, p - 1],$$
  is satisfied whenever $r_{a,1}$ is strictly convex and $r_{c,1}$ is convex. For a twice
  continuously differentiable strictly convex function on $(0, \infty)$, the second derivative is
  nonnegative and cannot vanish identically on any nonempty open subinterval, but it can vanish at
  isolated points.
- **Counterexample and formalization**:
  - `Papers.arxiv_2211_10835.counterexample_remark1_strictConvex_secondDeriv_zero`
    (`RateFunctions.lean`) verifies that $r_{a,1}(n) = (n^2 + 2) e^{-n}$ is a smooth, positive,
    strictly decreasing, strictly convex accuracy rate function on $(0, \infty)$ with
    $r_{a,1}''(n) = (n - 2)^2 e^{-n}$, and $r_{c,1}(n) = n$ is a smooth convex cost rate
    function, yet for every $c_{a,1}, c_{c,1} > 0$,
    $$c_{a,1} r_{a,1}''(2) + c_{c,1} r_{c,1}''(2) = 0.$$
  - For all canonical algebraic and exponential decay rates $n^{-\alpha}$ and $e^{-\alpha n}$
    ($\alpha > 0$) in the paper, $r_{a,1}'' > 0$ holds everywhere on $(0, \infty)$
    (`pos_comb_iteratedDeriv_two_of_convexOn`). Moreover, strict convexity of $h_1$ alone still
    guarantees a unique global minimizer of $u_1$ on $[1, p - 1]$ even when $h_1''$ has isolated
    zeros, as proved in `Papers.arxiv_2211_10835.prop_obj_1D_convexity_of_strictConvexOn`
    (`SingleModel.lean`).

### 3. Minor Notational Typographical Notes

- **Standard Monte Carlo display (Section 2.1)**: The inline display for $\hat{E}_{m_0}^{(0)}$
  writes $\frac{1}{m_0} f^{(0)}(\boldsymbol{\theta}_i)$ without the summation
  $\sum_{i=1}^{m_0}$ shown in the displayed equation for the standard Monte Carlo estimator later
  in Section 2.1; formalized via `ProbabilityTheory.mcSampleMean`.
- **Stage-2 constant labels (Section 4.1.5)**: In the Thermal Block two-model discussion, the prose
  swaps the symbols $\kappa_1$ and $\kappa_2$ relative to Eq. (3.12) and prints
  $\hat{c}_{a,3} = \kappa_2 c_{a,3}$ instead of $\hat{c}_{a,2} = \kappa_2 c_{a,2}$ while reporting
  the numerical values $\kappa_1 = 2.0061 \times 10^{-5}$ and $\kappa_2 = 2.1227 \times 10^{-4}$
  used in Figure 5. `MultiModel.lean` uses these exact numerical constants and the stage-2 index
  $\hat{c}_{a,2} = \kappa_2 c_{a,2}$.
- **Stage-3 constant labels and printed residual (Section 4.2.6)**: In the ASDEX Upgrade DNN
  discussion (adding the DNN after the coarse-grid model $f^{(1)}$ with $\rho_1 = 0.9990$ and
  $w_1 = 0.0849$), Section 4.2.6 repeats the $\kappa_1/\kappa_2$ swap relative to Eqs.
  (3.12)–(3.13), writing $h_3(n_3) = \kappa_2 + \hat{c}_{a,3} r_{a,3}(n_3) + c_{c,3} r_{c,3}(n_3)$
  with $\kappa_2 = w_1 = 0.0849$ and $\hat{c}_{a,3} = \kappa_1 c_{a,3}$ rather than the canonical
  Eq. (3.13) form $\kappa_1 + w_1 c_{a,3} r_{a,3}(n_3) + c_{c,3} r_{c,3}(n_3)$, and additionally
  prints $\kappa_1 = 0.0018$ instead of $1 - \rho_1^2 = 1 - 0.999^2 = 0.001999$. Because
  $0.0018 < 0.001999 < 0.0849$, $h_3''(n_3) > 0$ on $[1, 24330]$ holds in all three versions;
  `MultiModel.lean` formalizes the literal printed version (`augDNNH3Printed`,
  `aug_dnn_printed_extraStrictConvex_on_Icc`), the swapped version with $1 - 0.999^2 = 0.001999$
  (`augDNNH3`, `aug_dnn_extraStrictConvex_on_Icc`), and the canonical Eq. (3.13) version with
  $\hat{c}_{a,3} = w_1 c_{a,3}$ (`augDNNH3Canonical`, `aug_dnn_canonical_extraStrictConvex_on_Icc`).

## Source & Attribution

- **Title**: *Context-aware learning of hierarchies of low-fidelity models for multi-fidelity uncertainty quantification*
- **Author(s)**: Ionuț-Gabriel Farcaș, Benjamin Peherstorfer, Frank Jenko, Tobias Neckel, Hans-Joachim Bungartz
- **Copyright**: Copyright © 2022 Ionuț-Gabriel Farcaș, Benjamin Peherstorfer, Frank Jenko, Tobias Neckel, Hans-Joachim Bungartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10835 (`arXiv:2211.10835v1`); arXiv math.NA (2022), submitted 2022-11-19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in
*Context-aware learning of hierarchies of low-fidelity models for multi-fidelity uncertainty
quantification* (`arXiv:2211.10835v1`, submitted 2022-11-19). Every declaration lives inside
`namespace Papers.arxiv_2211_10835` and is verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The formalization covers all analytical results in Sections 2 and 3 (static multi-fidelity Monte
Carlo variance and optimal allocation, context-aware bi-fidelity and multi-model MSE functionals,
Assumptions 1 and 2, Lemma 1, Propositions 1–4, and Remarks 1–2) as well as the analytical
convexity, stationary-point, and replicate-MSE claims in Section 4 (the Thermal Block reduced-basis
and $\varepsilon$-support vector regression experiments and the ASDEX Upgrade coarse-grid,
sparse-grid, and deep neural network experiments). Minor source discrepancies in Eq. (3.12) /
Lemma 1, Remark 1, and Sections 4.1.5 / 4.2.6 are documented with compiling counterexamples and
repairs in `## Formalization Notes`. External PDE/FEM/RB/SVR/GENE/DNN simulation runs and empirical
timing plots are outside the scope of this analytical formalization.

## Module Map

- [`Papers/arxiv_2211_10835/StaticMFMC.lean`](Papers/arxiv_2211_10835/StaticMFMC.lean): static MFMC estimator, sample-reuse
  covariance and variance orthogonality on probability spaces, optimal control-variate weights and
  sample allocations, standard Monte Carlo baseline, context-aware bi-fidelity and multi-model MSE
  functionals, and a concrete $k = 2$ Rademacher hierarchy witness.
- [`Papers/arxiv_2211_10835/RateFunctions.lean`](Papers/arxiv_2211_10835/RateFunctions.lean): accuracy and cost rate
  assumptions (Assumptions 1–2), canonical algebraic and exponential decay/growth rate families,
  stationary-point existence, univariate perspective-ratio objective calculus, and a counterexample
  for isolated zeros of $r_a''$.
- [`Papers/arxiv_2211_10835/SingleModel.lean`](Papers/arxiv_2211_10835/SingleModel.lean): single-low-fidelity-model ($k = 1$)
  CA-MFMC MSE upper-bound chain, objective $u_1$, Proposition 1, Remark 1, Proposition 2, and the
  Thermal Block reduced-basis single-model upper bound ($n_1^* \le 18$).
- [`Papers/arxiv_2211_10835/MultiModel.lean`](Papers/arxiv_2211_10835/MultiModel.lean): multi-model CA-MFMC MSE upper bound
  (Lemma 1) with index-typo counterexample, coupled sequential minimizer `caMFMCSeqMinimizer`,
  sequential objective $u_j$, Propositions 3–4 (uniform budget-independent bounding),
  model-reordering invariance (Remark 2), empirical replicate MSE, and the Thermal Block
  (RB + $\varepsilon$-SVR) and ASDEX Upgrade (coarse-grid + SG + DNN) scenario verifications.

## Key Formalized Results

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Static MFMC estimator & unbiasedness (§2.1) | `mfmcEstimator`, `randomMFMCEstimator`, `integral_randomMFMCEstimator_eq`, `integral_randomMFMCEstimator_eq_of_identDistrib` | `StaticMFMC` |
| Sample-reuse variance, MSE & optimal allocation (§2.1) | `MFMCHierarchyOrdered`, `variance_randomMFMCEstimator_eq_of_iid`, `meanSquaredError_randomMFMCEstimator_eq_of_iid`, `mfmcOptSampleReal_strictMono`, `mfmcOptimalMSE_le_meanSquaredError_randomMFMCEstimator` | `StaticMFMC` |
| Standard MC baseline (§2.1) | `randomMFMCEstimator_zero`, `meanSquaredError_standardMC_eq`, `mfmcOptimalMSE_zero` | `StaticMFMC` |
| Context-aware bi-fidelity & multi-model MSE (§2, Eq. (3.1)) | `caBiFidelityMSE`, `caBiFidelityMSE_le_algebraic`, `caMFMCMSE`, `caMFMCMSE_eq_mfmcOptimalMSE` | `StaticMFMC` |
| Assumptions 1 & 2 (§3.1) & rate families | `IsAccuracyRateFunction`, `SatisfiesAccuracyRateBound`, `IsCostRateFunction`, `SatisfiesCostRateBound`, `algebraicDecayRate`, `expDecayRate`, `algebraicGrowthRate`, `expGrowthRate` | `RateFunctions` |
| 1D CA-MFMC MSE upper-bound chain (Eqs. (3.2)–(3.4)) | `caBiFidelityMSE_le_mean_ineq`, `caBiFidelityMSE_le_rho`, `caBiFidelityMSE_le_general_rates`, `caMFMCMSE_one_le_general_rates` | `SingleModel` |
| Proposition 1 & Remark 1 (§3.2) | `caMFMCObj1D`, `prop_obj_1D_convexity`, `prop_obj_1D_convexity_of_strictConvexOn`, `prop_obj_1D_convexity_of_canonical_rates`, `counterexample_remark1_strictConvex_secondDeriv_zero` | `SingleModel`, `RateFunctions` |
| Proposition 2 (§3.2) & Thermal Block RB bound (§4.1.4) | `prop_obj_1D_n_star_boundness`, `prop_obj_1D_n_star_boundness_algebraic`, `prop_obj_1D_n_star_boundness_exp_algebraic`, `tb_rb_n1_star_existsUnique_le_18` | `SingleModel` |
| Lemma 1 & Eq. (3.12) repair (§3.3) | `caMFMCRemainingBudget`, `caMFMCAccumResidual`, `lm_BoundMSEMulti`, `counterexample_lemma1_pk_index_typo` | `MultiModel` |
| Propositions 3 & 4 (§3.3) | `caMFMCSeqMinimizer`, `caMFMCObjSeq`, `prop_MultiCAMFMC_step`, `prop_MultiCAMFMC`, `prop_BoundMulti_step`, `prop_BoundMulti`, `prop_BoundMulti_algebraic_nonempty` | `MultiModel` |
| Remark 2 (§3.3) | `caMFMCMSE_eq_mfmcOptimalMSE_of_ordered`, `caMFMCRemainingBudget_perm_eq`, `mfmcCost_perm_eq`, `remark2_reordered_caMFMCMSE_eq_mfmcOptimalMSE` | `MultiModel` |
| Section 4 replicate MSE & scenario verifications (Eq. (4.3), Tables 1–6) | `empiricalReplicateMSE`, `tb_svr_extraStrictConvex_on_Icc`, `aug_sg_strictConvex_on_Ioi`, `aug_dnn_printed_extraStrictConvex_on_Icc`, `aug_dnn_extraStrictConvex_on_Icc`, `aug_dnn_canonical_extraStrictConvex_on_Icc` | `MultiModel` |
