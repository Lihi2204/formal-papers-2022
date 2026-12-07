# Formalization of arXiv:2203.04527v2 — *On the Stability of Krasnosel'skiĭ–Mann Iterations*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing Hui Ouyang, *On the Stability of Krasnosel'skiĭ–Mann Iterations* ([`arXiv:2203.04527v2`](https://arxiv.org/abs/2203.04527v2), submitted March 9, 2022; v2 dated March 25, 2022; `main.tex`), together with Lean counterexamples and sharp amended statements.

### 1. Missing Non-Containment Condition in Metric-Subregularity Rate Bounds

- **Source locations**:
  - `main.tex`, Section 2, Proposition 2.18(ii)(a) (lines 629–638).
  - `main.tex`, Section 4.3, Theorem 4.9(ii)(b)(i) (lines 1325–1330).
- **Note**:
  - Proposition 2.18(ii) assumes that $\mathrm{Id} - T$ is metrically subregular at $\bar{x} \in \mathrm{Fix}\,T$ for $0$, i.e., there exist $\kappa > 0$ and $\delta > 0$ such that $\mathrm{d}(x, \mathrm{Fix}\,T) \le \kappa \|x - Tx\|$ for all $x \in B[\bar{x}; \delta]$, defines
    $$\rho := \left(1 - \frac{\lambda(1 - \lambda\alpha)}{\alpha \kappa^2}\right)^{1/2},$$
    and asserts in part (ii)(a) that $\rho \in \left[0, (1 + \lambda(1 - \lambda\alpha)/(\alpha\kappa^2))^{-1/2}\right) \subseteq [0, 1)$.
  - Theorem 4.9(ii)(b)(i) likewise assumes metric subregularity of $\mathrm{Id} - T_k$ at $\bar{x}$ with constants $\gamma_k > 0$ on $B[\bar{x}; \delta_k]$ ($\delta := \inf_k \delta_k > 0$), sets $\gamma := \limsup_{k \to \infty} \gamma_k < \infty$ and $\rho := \limsup_{k \to \infty} \rho_k$, and asserts the same strict upper bound with $\gamma^2$ in the denominator.
  - Whenever $B[\bar{x}; \delta] \subseteq \mathrm{Fix}\,T$ (respectively $B[\bar{x}; \delta] \subseteq C$), the subregularity inequality reduces to $0 \le \kappa \|x - Tx\|$ on $B[\bar{x}; \delta]$, which holds vacuously for *any* $\kappa > 0$ (respectively any $\gamma_k > 0$). Thus $\kappa$ can be chosen small enough that $1 - \frac{\lambda(1 - \lambda\alpha)}{\alpha \kappa^2} < 0$, and $(\gamma_k)$ can even tend to $0$ so that $\gamma = 0$. (By contrast, Theorem 5.6 avoids this issue because its derived constant $\gamma_k = 1 + \kappa/c_k$ satisfies $\gamma_k > 1$ unconditionally.)
- **Lean counterexamples**:
  - `Papers.arxiv_2203_04527.counterexample_proposition_TFMetricSubreg_radicand_neg` in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean): on $\mathcal{H} = \mathbb{R}$ with $T = \mathrm{P}_{[-1, 1]}$ ($\frac{1}{2}$-averaged, $\mathrm{Fix}\,T = [-1, 1]$), $\alpha = \frac{1}{2}$, $\lambda = 1$, $\bar{x} = 0$, $\delta = \frac{1}{2}$, and $\kappa = \frac{1}{2}$, all stated hypotheses of Proposition 2.18(ii) hold, yet the radicand evaluates to $-3 < 0$.
  - `Papers.arxiv_2203_04527.counterexample_theorem_KMI_rate_bound` in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean): on $\mathcal{H} = \mathbb{R}$ with $T_k = \mathrm{P}_{[-1, 1]}$, $\alpha_k = \frac{1}{2}$, $\lambda_k = 1$, $\bar{x} = 0$, $\delta_k = \frac{1}{2}$, $\gamma_k = \frac{1}{k+1}$, and $x_0 = 0$, all stated hypotheses of Theorem 4.9(ii)(b) hold, yet every radicand for $k \ge 1$ is strictly negative ($1 - (k+1)^2 < 0$), $\gamma = \limsup_k \gamma_k = 0$, and the strict rate inequality fails.
- **Amended statements**:
  - Adding the non-containment condition $\neg(B[\bar{x}; \delta] \subseteq \mathrm{Fix}\,T)$ (resp. $\neg(B[\bar{x}; \delta] \subseteq C)$), or equivalently assuming radicand nonnegativity $\lambda(1 - \lambda\alpha) \le \alpha\kappa^2$, restores nonnegativity of the radicands and $\gamma > 0$; this is proved in `Papers.arxiv_2203_04527.averaged_metricSubreg_contraction` ([`Auxiliary.lean`](Papers/arxiv_2203_04527/Auxiliary.lean)) and `Papers.arxiv_2203_04527.exactNonstationaryKM_subreg` ([`KrasnoselskiiMann.lean`](Papers/arxiv_2203_04527/KrasnoselskiiMann.lean)), with a non-degenerate linear witness in `Papers.arxiv_2203_04527.witness_theorem_KMI_repaired_linear` ([`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean)).
  - Moreover, parts (ii)(b)(ii)–(iii) of Theorem 4.9 (geometric tail distance contraction, $R$-linear convergence to $\hat{x} \in C$, and $\hat{x} = \mathrm{P}_C x_0$ for affine $C$) hold unconditionally without the non-containment hypothesis and are proved in full generality in `Papers.arxiv_2203_04527.exactNonstationaryKM_linear_converges` ([`KrasnoselskiiMann.lean`](Papers/arxiv_2203_04527/KrasnoselskiiMann.lean)).

### 2. Affine-Set Limit Formula for Inexact Non-Stationary KM Iterations

- **Source location**: `main.tex`, Section 4.3, Theorem 4.11 (second sentence, line 1406, and proof line 1448).
- **Note**:
  - The second sentence of Theorem 4.11 asserts: *"In particular, if $C$ is affine, then $(x_k)_{k \in \mathbb{N}}$ converges strongly to $\mathrm{P}_C x_0$."*
  - While the proof cites the Fejér projection-invariance criterion `[BC2017, Proposition 5.9(ii)]`, an inexact sequence $x_{k+1} = (1 - \lambda_k)x_k + \lambda_k T_k x_k + \eta_k e_k$ is in general only quasi-Fejér monotone, not Fejér monotone. Writing $C = x_0' + V$ with closed linear direction subspace $V$, each step shifts the nearest-point projection by $\eta_k \mathrm{P}_V e_k$, so the true limit is
    $$\hat{x} = \mathrm{P}_C x_0 + \sum_{k=0}^\infty \eta_k \mathrm{P}_V e_k,$$
    which differs from $\mathrm{P}_C x_0$ whenever $\sum_{k=0}^\infty \eta_k \mathrm{P}_V e_k \neq 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2203_04527.counterexample_proposition_KMI_affine_limit` in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean): on $\mathcal{H} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with the closed affine line $C = \{(u_0, u_1) : u_1 = 0\}$, $T_k = \mathrm{P}_C$, $\alpha_k = \frac{1}{2}$, $\lambda_k = 1$, $\bar{x} = (0, 0)$, $\delta_k = 2$, $\gamma_k = 1$, $\tau = 1$, $x_0 = (0, 0)$, $\eta_0 = 1$, $e_0 = (1, 0)$, and $e_{k+1} = 0$, every hypothesis of Theorem 4.11 holds and $C$ is affine, yet $x_k = (1, 0)$ for all $k \ge 1$, so $x_k \to (1, 0) \neq (0, 0) = \mathrm{P}_C x_0$; instead $(1, 0)$ equals the exact formula $\mathrm{P}_C x_0 + \sum_{k=0}^\infty \eta_k \mathrm{P}_V e_k$.
- **Amended statements**:
  - `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges` ([`KrasnoselskiiMann.lean`](Papers/arxiv_2203_04527/KrasnoselskiiMann.lean)) proves the first sentence ($\exists \hat{x} \in C,\, x_k \to \hat{x}$), and `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges_affine` establishes the exact limit formula $\hat{x} = \mathrm{P}_C x_0 + \sum_{k=0}^\infty \eta_k \mathrm{P}_V e_k$.

## Source & Attribution

- **Title**: *On the Stability of Krasnosel'skiĭ–Mann Iterations*
- **Author**: Hui Ouyang
- **Source**: [arXiv:2203.04527v2](https://arxiv.org/abs/2203.04527v2) (submitted March 9, 2022; v2 dated March 25, 2022; LaTeX source in `main.tex`)
- **Copyright**: Copyright © 2022 Hui Ouyang (retained by the author under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([Legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided "as is" without warranties of any kind (Section 5 of CC BY 4.0).
- **Modification Notice**: The Lean 4 formalization modules in [`Papers/arxiv_2203_04527.lean`](Papers/arxiv_2203_04527/) and [`Papers/arxiv_2203_04527/`](./) as well as this `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author is implied.

## Overview & Scope

- **Umbrella Target**: `Papers.arxiv_2203_04527` ([`Papers/arxiv_2203_04527.lean`](Papers/arxiv_2203_04527/)).
- **Scope**: Complete formalization of all definitions, facts, lemmas, propositions, theorems, and corollaries in Sections 2–5 of the manuscript (Sections 1 and 6 consist of introductory motivation, notation, and concluding remarks). Every result is formalized over real Hilbert spaces using canonical types (`Optimization.IsQuasiNonexpansiveOn`, `Optimization.IsFirmlyNonexpansiveOn`, `Optimization.IsAveragedOn`, `MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.resolvent`, `VariationalAnalysis.IsMetricallySubregularAt`, `Optimization.IsAffineSet`, `Optimization.IsQuasiFejerMonotone`, and `Optimization.weakSeqClusterSet`).
- **Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only); zero `sorry`, `admit`, `axiom`, or `native_decide`.

Two statement discrepancies found during formalization—a missing non-containment condition in the metric-subregularity rate bounds (Proposition 2.18(ii)(a) and Theorem 4.9(ii)(b)(i)) and the exact perturbation shift in the affine-set limit formula (Theorem 4.11)—are proved in amended form and accompanied by explicit Lean counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean) and `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Coverage |
|:--- |:--- |:--- |
| Section 2 (Auxiliary Results) | [`Auxiliary.lean`](Papers/arxiv_2203_04527/Auxiliary.lean) | Deterministic Robbins–Siegmund quasi-Fejér lemma (`robbins_siegmund_ineq`), closedness and convexity of fixed-point sets (`quasinonexpansiveOn_isClosed_and_convex_fixedPointsOn`), averaged and firmly nonexpansive operator calculus (`isFirmlyNonexpansiveOn_iff_isAveragedOn_half`, `isAveragedOn_krasnoselskiiAvg_iff`, `averaged_exists_nonexpansive`, `averaged_step_norm_sq_le`, `averaged_step_norm_le_and_residual`), maximal monotone resolvent identities and Yosida weak-cluster inclusion (`isMaximalMonotone_iff_firmlyNonexpansiveOn_resolvent`, `resolvent_comp_id_eq`, `weakSeqClusterSet_subset_zeroSet_of_tendsto_yosida`), metric subregularity contraction (`averaged_metricSubreg_contraction`), and resolvent subregularity equivalence (`isMetricallySubregularAt_iff_resolvent`). |
| Section 3 (Convergence of the Perturbed or Approximate Method) | [`PerturbedMethod.lean`](Papers/arxiv_2203_04527/PerturbedMethod.lean) | Weak and strong convergence of approximate iterations from translated basic methods (`approximateMethod_converges_of_translated`, `approximateMethod_converges_in_closed`), boundedness and convergence of perturbed-and-approximate methods (`perturbedMethod_bounded`, `perturbedMethod_converges`), and uniform ball-supremum stability (`perturbedMethod_converges_of_sup_summable`). |
| Section 4 (Convergence of Relaxation Variants of Krasnosel'skiĭ–Mann Iterations) | [`KrasnoselskiiMann.lean`](Papers/arxiv_2203_04527/KrasnoselskiiMann.lean) | Classical KM weak convergence (`krasnoselskiiMann_weak_converges`), inexact non-stationary KM anchor bounds, quasi-Fejér monotonicity, and residual decay (`inexactKM_norm_sub_le`, `inexactKM_basic`, `inexactKM_summable_residual_sq_of_liminf_lam`, `inexactKM_quasiFejer_cor`), weak convergence of inexact and non-stationary KM (`inexactKM_weak_converges`, `inexactNonstationaryKM_converges_of_translated`, `inexactNonstationaryKM_weak_converges`), R-linear convergence under metric subregularity (`exactNonstationaryKM_isFejerMonotone`, `exactNonstationaryKM_infDist_le`, `exactNonstationaryKM_subreg`, `exactNonstationaryKM_linear_converges`), and strong convergence with the exact affine-set limit formula (`inexactNonstationaryKM_strong_converges`, `inexactNonstationaryKM_strong_converges_affine`). |
| Section 5 (Convergence of Generalized Proximal Point Algorithms) | [`ProximalPoint.lean`](Papers/arxiv_2203_04527/ProximalPoint.lean) | GPPA quasi-Fejér inequalities and divergent-weight `liminf` Yosida decay (`gppa_step_norm_sq_le`, `gppa_quasiFejer_props`, `gppa_divergent_weights`, `gppa_liminf_yosida_zero`), reflected-resolvent estimates (`resolvent_reflection_diff_le`, `resolvent_residual_succ_le`, `resolvent_residual_div_succ_le`, `resolvent_yosida_tendsto_zero`), exact GPPA Yosida decay, weak convergence, and unconditional R-linear convergence (`resolvent_infDist_zero_apply_le`, `exactGPPA_yosida_norm_antitone`, `exactGPPA_yosida_tendsto_zero`, `exactGPPA_weak_converges`, `exactGPPA_isFejerMonotone`, `exactGPPA_infDist_le`, `exactGPPA_linear_converges`), and inexact GPPA/PPA weak and strong convergence (`inexactGPPA_converges_of_translated`, `inexactGPPA_weak_converges_of_summable`, `inexactGPPA_weak_converges`, `inexactPPA_weak_converges`, `inexactGPPA_strong_converges`). |
| Counterexamples & Repairs | [`ErrataCounterexamples.lean`](Papers/arxiv_2203_04527/ErrataCounterexamples.lean) | Explicit Hilbert-space counterexamples (`counterexample_proposition_TFMetricSubreg_radicand_neg`, `counterexample_theorem_KMI_rate_bound`, `counterexample_proposition_KMI_affine_limit`) and intended-domain verification of the repaired metric-subregularity theorem (`witness_theorem_KMI_repaired_linear`). |
