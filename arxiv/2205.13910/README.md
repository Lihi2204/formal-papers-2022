# Formalization of `arXiv:2205.13910`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, intermediate lemmas, regret bounds, weighted Poincaré
inequality on the $\ell_1$-sphere, and Lipschitz integration-by-parts results from
`neurips_submission.tex` (`arXiv:2205.13910`). All declarations
reside strictly inside `namespace Papers.arxiv_2205_13910`, exported via
`Papers/arxiv_2205_13910.lean`, and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms or megatheorems.

## Source & Attribution

- **Title**: *A gradient estimator via L1-randomization for online zero-order optimization with two point feedback*
- **Author(s)**: Arya Akhavan, Evgenii Chzhen, Massimiliano Pontil, Alexandre B. Tsybakov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.13910 (`arXiv:2205.13910v2`); arXiv math.ST
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Summary

- **Compiled source formalized**: `neurips_submission.tex`
  (Sections 1–7 and Appendices A–D). All theorems, corollaries, examples, and proof lemmas are
  proved under standard Lean axioms.
- **Source discrepancies & repairs**: Five statement discrepancies in `neurips_submission.tex` are
  documented with compiling standard-Lean-axioms counterexamples/witnesses and sharp repairs in
  [Formalization Notes](#formalization-notes):
  1. Section 2 (`neurips_submission.tex:234`): sign/indicator typo in the inverse-transform
     Laplace sampling formula (`laplaceLitSample_pushforward_ne_laplaceMeasure`, repaired by
     `laplaceInverseCDF_pushforward`).
  2. Appendix A `thm:ipp` (`neurips_submission.tex:777-783`): omitted boundedness/decay hypotheses
     (`thm_ipp_unbounded_counterexample`, `thm_ipp_univ_counterexample`, repaired by
     `thm_ipp_smooth_bounded` and `thm_ipp_openPolyhedron`).
  3. Appendix B `lem:talagrand` (`neurips_submission.tex:829-840`): missing local absolute
     continuity (`lem_talagrand_counterexample` via `TauCeti.cantorFunction`, repaired by
     `laplace_poincare_1d_of_intervalIntegral`, `laplace_poincare_1d_of_lipschitz`, and
     `laplace_poincare_1d_of_contDiff`).
  4. Section 4 Corollary 1 (`cor1`, `neurips_submission.tex:364-369`): open ball $B_2^d$ is
     non-compact and `daArgmax` fails to exist (`cor1_open_ball_counterexample`, repaired on the
     closed unit $\ell_2$-ball in `cor1_closed_ball_repair`).
  5. Section 4 Theorem 2 (`noisy-reg`, `neurips_submission.tex:341-357` vs. `1041`): factor of
     $2$ discrepancy between the stated $\eta$ and proof $\eta$, plus `σ > 0` (`noisy_reg_eta_discrepancy_witness`; proved with constant `2.4` for `noisyRegEtaProof`, with `2.4` for `noisyRegEtaStated` when `3 ≤ d ≤ 23`, and with `2.46` for `noisyRegEtaStated` for all `d ≥ 3`).
- **Qualitative discussion & empirical plots**: Section 8 (`sec:discission`) commentary on
  extending non-adaptive results to unbounded closed convex domains and prior-work comparisons is
  informal discussion; Section 7 (`sec:exps`) numerical plots (`Figure 1`) are empirical
  curves, while the Section 7 test objective `numericalIllustrationLoss`, its convexity, its
  $2$-Lipschitzness w.r.t. $\ell_1$, and a joint intended-domain non-vacuity witness on the
  probability simplex (`secExps_simplex_nonvacuity`) are formally proved.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2205_13910.lean`](Papers/arxiv_2205_13910/) | Top-level umbrella re-exporting all 10 paper modules |
| [`Defs.lean`](Papers/arxiv_2205_13910/Defs.lean) | `Convex.lpNorm` bridges, `IsLpLipschitz`, `signVec`, `bSeq`, `regretRateFactor`, `IsOneStronglyConvexOn`, Algorithm 1 (`daArgmax`, `l1TwoPointEst`, `daGradHistory`, `daDual`, `daStepSize`, `daIter`, `daGrad`) |
| [`L1Geometry.lean`](Papers/arxiv_2205_13910/L1Geometry.lean) | `l1OpenBall`, `Optimization.l1Ball`, `l1Sphere`, exact volumes (`volume_l1Ball_one`, `volume_l1OpenBall`), facet charts, `l1SphereSurfaceMeasure`, `l1SphereSurfaceMeasure_univ_div_volume_l1OpenBall`, `uniformL1BallMeasure`, `uniformL1SphereMeasure` |
| [`L1Distributions.lean`](Papers/arxiv_2205_13910/L1Distributions.lean) | `laplaceProductMeasure`, inverse transform sampling (`laplaceInverseCDF_pushforward` & `laplaceLitSample` witness), `schechtmanZinn_*`, `bartheGuedonMendelsonNaor_*`, Lemma 2 (`integral_lpNorm_uniformL1BallMeasure_le`), `lem:2ndmoment_l1` (`integral_norm_sq_uniformL1SphereMeasure`) |
| [`IntegrationByParts.lean`](Papers/arxiv_2205_13910/IntegrationByParts.lean) | `thm:ipp` counterexamples & `thm_ipp_smooth_bounded`, polyhedral stratification of $B_1^d$, `l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure`, Lipschitz `thm:ipp2` (`integral_gradient_l1OpenBall`, `integral_gradient_uniformL1BallMeasure`) |
| [`DualAveraging.lean`](Papers/arxiv_2205_13910/DualAveraging.lean) | `exists_isMaxOn_dualObj`, `daArgmax_mem`, `continuous_daArgmax`, `measurable_daIter_*`, `da_constStep_regret_le` (Orabona Cor. 7.9), `da_adaptive_regret_le` (Orabona–Pál Thm. 1 + sharp `8.3` bound), $D \le \sqrt{8} R$, Examples 1 & 2 (`Convex.probSimplex`, `Convex.negEntropy`) |
| [`PoincareL1.lean`](Papers/arxiv_2205_13910/PoincareL1.lean) | `lem_talagrand_counterexample` & 1D Laplace Poincaré repairs, Lemma 3 (`var_uniformL1SphereMeasure_le_contDiff`, `_le_lipschitz`), `eq:bound_to_use_for_variance` (`var_uniformL1SphereMeasure_le_twelve`), Lemma 4 (`integral_lpNorm_l1TwoPointEst_sq_le_canceling`, `_noisy`) |
| [`Smoothing.lean`](Papers/arxiv_2205_13910/Smoothing.lean) | `l1Smoothed`, exact norm formula (`lpNorm_l1TwoPointEst`), `l2TwoPointEst` (`app:l2_description`), Lemma 1 (`hasGradientAt_l1Smoothed`, `gradient_l1Smoothed_eq`, `abs_l1Smoothed_sub_le`, `convexOn_l1Smoothed`, `le_l1Smoothed`) |
| [`CausalRegret.lean`](Papers/arxiv_2205_13910/CausalRegret.lean) | Step-size measurability, causal independence (`indepFun_current_of_iid_and_indep_noise`), expected smoothing inequalities, causal second-moment bounds (`expected_daGrad_lpNorm_sq_le_*`) |
| [`NonAdaptiveRegret.lean`](Papers/arxiv_2205_13910/NonAdaptiveRegret.lean) | `eq:meta_main` (`da_constStep_expected_regret_le_*`), Theorem 1 (`thm_no_noise_reg`), Theorem 2 (`thm_noisy_reg_of_etaProof`, `thm_noisy_reg_of_etaStated_le_23`, `thm_noisy_reg_of_etaStated`, `noisy_reg_eta_discrepancy_witness`), Corollary 1 (`cor1_open_ball_counterexample`, `cor1_closed_ball_repair`), Corollary 2 (`cor2`), `thm_no_noise_reg_simplex_l2` |
| [`AdaptiveRegret.lean`](Papers/arxiv_2205_13910/AdaptiveRegret.lean) | `eq:meta_ad` (`da_adaptive_expected_regret_le_*`), Theorem 3 (`thm_no_noise_ad`), Theorem 4 (`noisyAdH`, `thm_noisy_reg_ad`), Section 7 objective & simplex non-vacuity (`secExps_simplex_nonvacuity`) |

## Source-to-Lean Correspondence

| Compiled Source Item (`neurips_submission.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 2, Algorithm 1 (`algo:simplex`) | `daArgmax`, `l1TwoPointEst`, `daGradHistory`, `daDual`, `daStepSize`, `daIter`, `daGrad` |
| Sec. 2, Volume-to-area ratio (line 219) | `volume_l1OpenBall`, `l1SphereSurfaceMeasure_univ`, `l1SphereSurfaceMeasure_univ_div_volume_l1OpenBall` |
| Sec. 2, Computational norm formula (line 231) | `lpNorm_l1TwoPointEst` |
| Sec. 2, Inverse transform sampling (line 234) | `laplaceInverseCDF_pushforward`, `laplaceLitSample`, `laplaceLitSample_pushforward_ne_laplaceMeasure` |
| Sec. 3, Assumptions 1–3 (`main-ass`, `ass:no_noise`, `ass:noise`) & `1`-strong convexity | `IsOneStronglyConvexOn`, `isOneStronglyConvexOn_iff_subdifferential`, `IsLpLipschitz`, explicit theorem hypotheses |
| Sec. 3, Example 1 (`example1`) | `isOneStronglyConvexOn_half_lpNorm_sq` |
| Sec. 3, Example 2 (`ex:simplex_setup`) | `Convex.probSimplex`, `Convex.negEntropy` (`PaperLib.Analysis.Convex.SemiconvexSmooth`), `probSimplex_eq_nonneg_l1Sphere`, `nonempty_probSimplex`, `isOneStronglyConvexOn_negEntropy`, `negEntropy_sub_le_log` |
| Sec. 4, Sequence `b_q(d)` | `bSeq`, `bSeq_pos`, `regretRateFactor`, `sqrt_bSeq_mul_rpow_le_regretRateFactor` |
| Sec. 4, Theorem 1 (`no-noise-reg`) | `thm_no_noise_reg` |
| Sec. 4, Theorem 2 (`noisy-reg`) | `thm_noisy_reg_of_etaProof`, `thm_noisy_reg_of_etaStated_le_23`, `thm_noisy_reg_of_etaStated`, `noisy_reg_eta_discrepancy_witness` |
| Sec. 4, Corollary 1 (`cor1`) | `cor1_open_ball_counterexample`, `cor1_closed_ball_repair` |
| Sec. 4, Corollary 2 (`cor2`) & $p=1, q=2$ remark (line 379) | `cor2`, `thm_no_noise_reg_simplex_l2` |
| Sec. 5, Theorem 3 (`no-noise-ad`) | `thm_no_noise_ad` |
| Sec. 5, Theorem 4 (`noisy-reg-ad`) | `noisyAdH`, `thm_noisy_reg_ad` |
| Sec. 6.1, Lemma 1 (`unb-est`, `eq:lem1`) | `l1Smoothed`, `hasGradientAt_l1Smoothed`, `gradient_l1Smoothed_eq`, `abs_l1Smoothed_sub_le`, `convexOn_l1Smoothed`, `le_l1Smoothed` |
| Sec. 6.1, Lemma 2 (`eq:moments_uniform_l1`) | `integral_lpNorm_uniformL1BallMeasure_le` |
| Sec. 6.2, Lemma 3 (`lem:poincare_like_2`) & Remark (`eq:bound_to_use_for_variance`) | `var_uniformL1SphereMeasure_le_contDiff`, `var_uniformL1SphereMeasure_le_lipschitz`, `var_uniformL1SphereMeasure_le_twelve`, `var_uniformL1SphereMeasure_le_twelve_of_isLpLipschitz` |
| Sec. 6.2, Lemma 4 (`var`) | `integral_lpNorm_l1TwoPointEst_sq_le_canceling`, `integral_lpNorm_l1TwoPointEst_sq_le_noisy`, `expected_daGrad_lpNorm_sq_le_*` |
| Sec. 7, Benchmark objective (`sec:exps`) | `numericalIllustrationCenter`, `numericalIllustrationLoss`, `convexOn_numericalIllustrationLoss`, `isLpLipschitz_numericalIllustrationLoss`, `secExps_simplex_nonvacuity` |
| App. A, Stokes' theorem (`thm:ipp`) | `thm_ipp_unbounded_counterexample`, `thm_ipp_univ_counterexample`, `thm_ipp_smooth_bounded`, `thm_ipp_openPolyhedron` |
| App. A, Theorem `thm:ipp2` | `integral_gradient_l1OpenBall`, `integral_gradient_l1OpenBall_hausdorff`, `integral_gradient_uniformL1BallMeasure` |
| App. B, Lemma `lem:talagrand` | `lem_talagrand_counterexample`, `laplace_poincare_1d_of_intervalIntegral`, `laplace_poincare_1d_of_lipschitz`, `laplace_poincare_1d_of_contDiff` |
| App. B, Schechtman–Zinn (`eq:SZ90`) & `lem:2ndmoment_l1` | `schechtmanZinn_joint`, `schechtmanZinn_sphere`, `schechtmanZinn_radius`, `schechtmanZinn_indepFun`, `integral_norm_sq_uniformL1SphereMeasure` |
| App. C, Meta-regret (`eq:meta_main`, `eq:meta_ad`) | `da_constStep_expected_regret_le_*`, `da_adaptive_expected_regret_le_*` |
| App. D, Shamir's estimator (`app:l2_description`) | `l2TwoPointEst` |

## Verification

Build and verify the formalization with scoped targets:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_13910'
lake exe axioms --module 'Papers.arxiv_2205_13910'
```

## Formalization Notes

Formalization notes and statement discrepancies identified while formalizing the compiled source
`neurips_submission.tex` of Arya Akhavan, Evgenii Chzhen,
Massimiliano Pontil, and Alexandre B. Tsybakov, *A gradient estimator via L1-randomization for
online zero-order optimization with two point feedback* (`arXiv:2205.13910`). Every
counterexample, discrepancy witness, and repaired theorem listed below is formalized and proved
in `Papers/arxiv_2205_13910/` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

---

### 1. Statement Discrepancies (with Compiling Witnesses and Repairs)

### 1.1 Section 2 Inverse Transform Sampling Indicator (`neurips_submission.tex:234`)

- **Source text (`neurips_submission.tex:234`, `arXiv:2205.13910`)**:
  > *"Indeed, if $U$ is distributed uniformly on $(0, 1)$, then
  > $\log(2U)\mathbf{1}\{U > 1/2\} - \log(2 - 2U)\mathbf{1}\{U \geq 1/2\}$ follows centered
  > scaled Laplace distribution."*
- **Discrepancy**: For $u \in (1/2, 1)$, both $\log(2u) > 0$ and $-\log(2 - 2u) > 0$, while for
  $u \in (0, 1/2)$ both terms vanish; hence the literal expression is everywhere nonnegative on
  $(0, 1)$ and assigns mass $0$ to $(-\infty, 0)$, so it cannot follow the symmetric centered
  unit-scale Laplace distribution.
- **Formal witness (`Papers/arxiv_2205_13910/L1Distributions.lean`)**:
  - `laplaceLitSample`: literal formula written at line 234.
  - `laplaceLitSample_nonneg_on_Ioo`: proves `0 ≤ laplaceLitSample u` for all `u ∈ Set.Ioo 0 1`.
  - `laplaceLitSample_pushforward_ne_laplaceMeasure`: proves that pushing the uniform measure on
    `Set.Ioo (0 : ℝ) 1` forward by `laplaceLitSample` is not equal to
    `TauCeti.Probability.laplaceMeasure 0 1`.
- **Repair**: Changing the first indicator to $\mathbf{1}\{U \le 1/2\}$ (equivalently
  $\log(2u)\mathbf{1}_{u \le 1/2} - \log(2 - 2u)\mathbf{1}_{u > 1/2}$) yields the exact inverse
  CDF, proved in `laplaceInverseCDF_pushforward` to push the uniform distribution on `(0, 1)`
  forward to `TauCeti.Probability.laplaceMeasure 0 1`.

### 1.2 Appendix A Theorem `thm:ipp` Missing Boundedness / Decay Hypotheses (`neurips_submission.tex:777-783`)

- **Source text (`neurips_submission.tex:777-783`, `arXiv:2205.13910`)**:
  > *"Let $D$ be an open connected subset of $\mathbb{R}^d$ with a piecewise smooth boundary
  > $\partial D$ oriented by the outward unit normal $\mathbf{n}$. Let $g$ be a continuously
  > differentiable function in $D \cup \partial D$. Then
  > $\int_D \nabla g(\mathbf{u})\,d\mathbf{u} = \int_{\partial D} g(\zeta)\mathbf{n}(\zeta)\,dS(\zeta)$."*
- **Discrepancy**: Without requiring $D$ to be bounded (or imposing decay/flux vanishing at
  infinity), Stokes' / Gauss–Green identity fails on unbounded open connected domains even when
  $g$ is smooth and bounded, $\nabla g$ is integrable on $D$, and $g \mathbf{n}$ is integrable on
  $\partial D$.
- **Formal witnesses (`Papers/arxiv_2205_13910/IntegrationByParts.lean`)**:
  - `thm_ipp_unbounded_counterexample` (all `d ≥ 1`): on the unbounded open connected convex
    polyhedral cylinder $D = \{u \in \mathbb{R}^d : |u_j| < 1 \text{ for all } j \ne 0\}$ and
    bounded smooth $g(u) = \arctan(u_0)$, `IntegrableOn (gradient g) D volume` holds with
    $\int_D \nabla g = (2^{d-1}\pi) e_0$ (strictly positive $0$-th component), while every outward
    unit facet normal is orthogonal to $e_0$, so the $0$-th component of the boundary integral is
    identically $0$.
  - `thm_ipp_univ_counterexample` (all `d ≥ 1`): on $D = \mathbb{R}^d$ (`frontier D = ∅`),
    $g(u) = \arctan(u_0) \prod_{j \ne 0} \exp(-u_j^2)$ is $C^1$ with integrable $0$-th partial
    derivative whose integral equals $\pi \cdot (\sqrt{\pi})^{d-1} > 0$, while the boundary
    integral over $\emptyset$ is $0$.
- **Repair**:
  - `thm_ipp_smooth_bounded` (`d ≥ 2`): proves the identity on compact smooth-boundary domains
    $\Omega$ (`TauCeti.PDE.IsCompactSmoothDomain Ω`) for functions $C^1$ on an open neighborhood.
  - `thm_ipp_openPolyhedron` and `thm_ipp_l1OpenBall_contDiff`: prove the identity on bounded
    open convex polyhedra and specifically on $B_1^d$, feeding directly into the Lipschitz
    integration-by-parts theorem `thm:ipp2` (`integral_gradient_l1OpenBall`).

### 1.3 Appendix B Lemma `lem:talagrand` Missing Absolute Continuity (`neurips_submission.tex:829-840`)

- **Source text (`neurips_submission.tex:829-840`, `arXiv:2205.13910`)**:
  > *"Let $W$ be mean $0$ and scale parameter $1$ Laplace random variable. Let
  > $g: \mathbb{R} \to \mathbb{R}$ be continuous almost everywhere differentiable function such
  > that $\mathbb{E}[|g(W)|] < \infty$ and $\mathbb{E}[|g'(W)|] < \infty$ and
  > $\lim_{|w|\to\infty} g(w)\exp(-|w|) = 0$, then
  > $\mathbb{E}[(g(W) - \mathbb{E}[g(W)])^2] \leq 4\mathbb{E}[(g'(W))^2]$."*
- **Discrepancy**: Continuity together with almost-everywhere differentiability does not guarantee
  that $g$ is locally absolutely continuous (i.e., recovered from $g'$ via the fundamental theorem
  of calculus on compact intervals). The classical Cantor function satisfies every literal
  hypothesis of `lem:talagrand`, has $g' = 0$ almost everywhere, and yet is non-constant on
  $[0, 1]$, giving positive variance.
- **Formal witness (`Papers/arxiv_2205_13910/PoincareL1.lean`)**:
  - `lem_talagrand_counterexample`: proves that `TauCeti.cantorFunction` satisfies
    `Continuous`, a.e. differentiability, integrability of `|g|` and `|deriv g|` under
    `laplaceMeasure 0 1`, `g w * exp (-|w|) → 0` along `cocompact ℝ`, and
    `4 * ∫ w, (deriv g w)^2 ∂(laplaceMeasure 0 1) < variance g (laplaceMeasure 0 1)` (namely
    `0 < variance`).
- **Repair**:
  - `laplace_poincare_1d_of_intervalIntegral`: proves the inequality under the condition that `g'`
    is measurable and satisfies the fundamental theorem of calculus on every compact interval
    `[a, b]`.
  - `laplace_poincare_1d_of_lipschitz` and `laplace_poincare_1d_of_contDiff`: specialize this
    repair to all Lipschitz functions and all $C^1$ functions, covering all downstream uses in
    Lemma 3 (`lem:poincare_like_2`).

### 1.4 Section 4 Corollary 1 Open-Ball Non-Compactness (`neurips_submission.tex:364-369`)

- **Source text (`neurips_submission.tex:364-369`, `arXiv:2205.13910`)**:
  > *"Let $p = q = 2$ and $\Theta = B_2^d$. Then under Assumption 2 (`ass:no_noise`), Algorithm 1
  > with $V : \Theta \to \mathbb{R}$ defined in Example 1, satisfies
  > $\mathbb{E}[\sum_{t=1}^T (f_t(\mathbf{x}_t) - f_t(\mathbf{x}))] \le 11.9 \cdot L\sqrt{dT}$."*
- **Discrepancy**: In Section 1 (`neurips_submission.tex:176`), $B_p^d$ is defined as the **open**
  unit $\ell_p$-ball $\{x \in \mathbb{R}^d : \|x\|_p < 1\}$. Thus $B_2^d$ is open and not compact,
  contrary to Assumption 1 (`main-ass`, line 254), and the Algorithm 1 argmax step
  $\arg\max_{u \in B_2^d} \{\langle y, u \rangle - \frac{1}{2}\|u\|_2^2\}$ fails to attain a
  maximum whenever $\|y\|_2 \ge 1$.
- **Formal witness (`Papers/arxiv_2205_13910/NonAdaptiveRegret.lean`)**:
  - `cor1_open_ball_counterexample` (all `d ≥ 1`): proves `¬ IsCompact (Metric.ball 0 1)` and
    exhibits `y = e_0` (`‖e_0‖ = 1`) for which no point `x ∈ Metric.ball 0 1` maximizes
    `u ↦ ⟪y, u⟫ - (1 / 2) * Convex.lpNorm 2 u ^ 2` on `Metric.ball 0 1`.
- **Repair**:
  - `cor1_closed_ball_repair` (`d ≥ 3`): proves the exact $11.9 L \sqrt{d T}$ regret bound on the
    closed unit $\ell_2$-ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1` with
    $V(u) = \frac{1}{2}\|u\|_2^2$ and $p = q = 2$.

### 1.5 Section 4 Theorem 2 (`noisy-reg`) Step-Size Factor and `σ > 0` (`neurips_submission.tex:341-357, 1041`)

- **Source text (`neurips_submission.tex:343` vs. `1041`, `arXiv:2205.13910`)**:
  - The statement (`neurips_submission.tex:343`) writes
    $$\eta_{\mathrm{stated}} = \frac{R}{\sqrt{TL}}\left(\frac{\sigma \mathrm{b}_q(d)}{\sqrt{2}R}\sqrt{T d^{4 - 2/p}} + C_2 L d^{1 + 2/(q \wedge 2) - 2/p}\right)^{-1/2},$$
    whereas the proof (`neurips_submission.tex:1041`, after substituting `h` at line 1053) uses
    $$\eta_{\mathrm{proof}} = \frac{R}{\sqrt{TL}}\left(\frac{\sigma \mathrm{b}_q(d)}{2\sqrt{2}R}\sqrt{T d^{4 - 2/p}} + C_2 L d^{1 + 2/(q \wedge 2) - 2/p}\right)^{-1/2},$$
    which has an extra factor of $2$ in the denominator of the first term inside the parenthetical
    expression.
  - Additionally, the smoothing step `h` in line 345 scales with $\sigma^{1/2}$; for `h > 0`
    (required to divide by `h` in `l1TwoPointEst`), `σ > 0` is needed (when `σ = 0`, Theorem 1
    applies directly).
- **Formal witness (`Papers/arxiv_2205_13910/NonAdaptiveRegret.lean`)**:
  - `noisy_reg_eta_discrepancy_witness`: proves that `noisyRegEtaStated < noisyRegEtaProof` for
    all valid parameters, and that for every dimension `d ≥ 24` there exist valid parameters
    (`p = 2, q = 1, R = L = T = 1, σ = 10^12 * d`) for which the paper's meta-regret bound
    (`eq:meta_main` combined with Lemma 4 `var`) evaluated at `noisyRegEtaStated` strictly exceeds
    the stated right-hand side with constant `2.4`. (Consequently, the stated `2.4` bound for
    `noisyRegEtaStated` cannot be proved by `eq:meta_main` + Lemma 4 alone when `d ≥ 24`.)
- **Formalized results and repairs (`Papers/arxiv_2205_13910/NonAdaptiveRegret.lean`)**:
  - `thm_noisy_reg_of_etaProof`: proves the exact `2.4` bound under `σ > 0` using the proof's
    step size `noisyRegEtaProof`.
  - `thm_noisy_reg_of_etaStated_le_23`: proves that for `3 ≤ d ≤ 23`, the exact `2.4` bound
    still holds even with the literally stated step size `noisyRegEtaStated` (because the factor
    `d / (d + 1) ≤ 23 / 24` in `bSeq` absorbs the suboptimal constant).
  - `thm_noisy_reg_of_etaStated`: proves the bound for the literally stated `noisyRegEtaStated`
    across all `d ≥ 3` with second-term constant `2.46` in place of `2.4`.

---

### 2. Proof-Only Formalization Notes

Two intermediate calculations in the source proofs were adjusted transparently during formalization
without affecting any theorem statement:

1. **Lemma 3 (`lem:poincare_like_2`) Jacobian transpose (`neurips_submission.tex:851, 885-915`)**:
   In the proof of `lem:poincare_like_2`, the chain rule for $\nabla(G \circ T)$ writes
   $(\mathbf{I} - T(W)\mathrm{sign}(W)^\top)\nabla G(T(W))$ instead of the transpose
   $(\mathbf{I} - \mathrm{sign}(W) T(W)^\top)\nabla G(T(W))$, and introduces a radial factor
   $\|W\|_1^{1/2}$ in $F(W) = \|W\|_1^{1/2} G(T(W))$. In `PoincareL1.lean`, the exact statement of
   Lemma 3 is proved cleanly by applying Efron–Stein directly to $F_0(w) = G(T(w))$ and using
   the exact projection identity $T(w) \perp \nabla F_0(w)$ (via `thm:ipp2` / integration along
   coordinates) together with `lem:2ndmoment_l1`.
2. **Theorem 4 (`noisy-reg-ad`) discrete sum constant (`neurips_submission.tex:1092`)**:
   Line 1092 writes $\sum_{t=1}^T t^{1/2} \le \frac{2}{3} T^{3/2}$, which reverses the integral
   comparison (for instance, at $T = 1$ the left-hand side is $1 > 2/3$). In
   `DualAveraging.lean` and `AdaptiveRegret.lean`, the exact stated bound of Theorem 4
   (`110.6` and `5.9`) is proved for all `T : ℕ` by proving a sharper constant `8.3` (in place of
   `2√2.75 + 3.5√8 ≈ 13.216`) in the Orabona–Pál adaptive dual-averaging lemma alongside the valid
   elementary bound $\sum_{t=1}^T t^{1/2} \le T^{3/2}$ (`sum_succ_rpow_half_le`).
