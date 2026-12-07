# A Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natalia Kopteva and Martin Stynes, *"A Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion Equations"* ([`arXiv:2202.13357v2`](https://arxiv.org/abs/2202.13357v2), DOI [`10.1007/s10915-022-01936-2`](https://doi.org/10.1007/s10915-022-01936-2), *Journal of Scientific Computing*, 2022), from `MultitermL1_apostR3.tex`.

## Formalization Notes

The notes below record statement discrepancies, sign/exponent typos, and missing regularity hypotheses identified while formalizing Natalia Kopteva and Martin Stynes, *"A Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion Equations"*, `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, DOI `10.1007/s10915-022-01936-2`). Every counterexample and amended theorem below is formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Boundary $\mu_m = 0$ in Lemma 2.9 (`MultitermL1_apostR3.tex:353`)

- **Source text**: Line 353 states:
  > *"Suppose that $0 \le \mu_m < \dots < \mu_1 \le \beta \le 1$ and $a_j > 0$ for $j = 1, \dots, m$. Then $E_{(\mu_1, \dots, \mu_m), \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m}) \ge 0$ for all $t > 0$."*
  (Line 350 immediately above writes $0 < \mu_j < 1$.)
- **Issue**: Allowing $\mu_m = 0$ causes the defining multinomial Mittag-Leffler graded series (Eq. (2.5), lines 328–330) to diverge whenever $a_m \ge 1$ (since $t^{\mu_m} = 1$ and the $k$-th layer contains $(-a_m)^k / \Gamma(\beta)$), and lies outside the scope of Bazhlekova's Theorem 3.2 cited in the proof.
- **Compiling counterexample**: `Papers.arxiv_2202_13357.not_summable_multiML_of_mu_zero` (`Papers/arxiv_2202_13357/ConstantCoeffKernel.lean`) exhibits `m = 2`, `μ = ![1 / 2, 0]` (`0 ≤ μ 1 < μ 0 ≤ β = 1`), `a = ![1, 2]` (`a j > 0`), and `t = 1 > 0`, and proves that the defining series is not `Summable`.
- **Formalization**: `Papers.arxiv_2202_13357.lem_beta_lt_one` (`Papers/arxiv_2202_13357/ConstantCoeffKernel.lean`) restores strict positivity $0 < \mu_j$ (already satisfied by all applications in the paper, where $\mu_j = \alpha_1 - \alpha_i > 0$ or $\mu_m = \alpha_1 > 0$).

---

### 2. Omitted $1 / \Gamma(1 - \alpha_i)$ factor in Eq. (2.8) (`MultitermL1_apostR3.tex:396, 402`)

- **Source text**: In the proof of Lemma 2.11, lines 396 and 402 write the Volterra equation and operators as:
  $$\phi(t) + \sum_{i=2}^\ell \int_0^t (t - s)^{-\alpha_i} q_i(t)\,\phi(s)\,ds + \lambda \int_0^t \phi(s)\,ds = v(t) - \lambda w_0.$$
- **Issue**: By the Caputo derivative definition Eq. (1.4) (`L116–120`), each fractional term $q_i(t) D_t^{\alpha_i} w(t)$ contributes $\frac{1}{\Gamma(1 - \alpha_i)} q_i(t) \int_0^t (t - s)^{-\alpha_i} w'(s)\,ds$. The $1 / \Gamma(1 - \alpha_i)$ normalizing factor is omitted in lines 396 and 402.
- **Formalization**: `Papers.arxiv_2202_13357.lem_special` (`Papers/arxiv_2202_13357/SpecialAlphaOneIVP.lean`) formalizes the exact normalized Volterra equation with kernel $\frac{1}{\Gamma(1 - \alpha_i)} q_i(t) (t - s)^{-\alpha_i}$.

---

### 3. Exponent typo in the proof of Corollary 3.4 (`MultitermL1_apostR3.tex:543, 546`) and $\alpha = 1$ typo (`L555`)

- **Source text**: Lines 543 and 546 simplify $(1 - \hat\tau)^{\alpha_1 - \alpha_i}\,(1 - \hat\tau)^{1 - \alpha_1}$ to $(1 - \hat\tau)^{\alpha_i}$ and write $\rho_i(\hat\tau) \le (1 - \hat\tau)^{\alpha_i}$, whereas the corollary statement Eq. (3.7) (`L509`) states $\rho_i(s) \le (1 - s)^{1 - \alpha_i} < 1$. Additionally, line 555 writes $\alpha = 1$ in place of $\alpha_1 = 1$.
- **Issue**: $(\alpha_1 - \alpha_i) + (1 - \alpha_1) = 1 - \alpha_i$, not $\alpha_i$.
- **Formalization**: `Papers.arxiv_2202_13357.rhoI_le_rpow` and `rhoI_lt_one` (`Papers/arxiv_2202_13357/L2HypergeometricBounds.lean`) prove the stated bound $\rho_i(s) \le (1 - s)^{1 - \alpha_i} < 1$, and `cor_L2boundEE1_of_alpha_one` proves the $\alpha_1 = 1$ equivalence note at line 555.

---

### 4. Opposite sign in the Section 4 elliptic operator (`MultitermL1_apostR3.tex:581`)

- **Source text**: Line 581 defines the spatial operator for Section 4 as:
  $$\mathcal{L} u := \sum_{k=1}^d \bigl\{ a_k(x)\,\partial_{x_k}^2 u + b_k(x)\,\partial_{x_k} u \bigr\} + c(x)\,u, \qquad a_k > 0 \text{ in } \overline{\Omega},\ c \ge \lambda \ge 0.$$
- **Issue**: With $+\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u$ and $a_k > 0$, at an interior spatial minimum $x_0$ one has $a_k(x_0)\,\partial_{x_k}^2 v(x_0, t_0) \ge 0$, which reverses the sign needed in the comparison principle Lemma 4.1 (`L588–595`) and fails to give the subdiffusion operator $D_t^{\bar\alpha} + \mathcal{L}$.
- **Compiling counterexample**: `Papers.arxiv_2202_13357.elliptic_pos_sign_counterexample` (`Papers/arxiv_2202_13357/LinfWitnesses.lean`) takes $\Omega = (0, \pi)$, $T = 1$, $\alpha_1 = 1$, $q_1 = 1$, $a_1 = 1$, $b_1 = 0$, $c = 1 \ge \lambda = 1$, and $v(x, t) = (x - \pi/2)^2 - t$, verifying all regularity, initial, boundary, and differential inequality hypotheses with $+\partial_x^2$ while $v(\pi/2, 1) = -1 < 0$.
- **Formalization**: `Papers.arxiv_2202_13357.ellipticOp` (`Papers/arxiv_2202_13357/Defs.lean`) uses the subdiffusion elliptic sign $-\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u + \sum_{k=1}^d b_k(x)\,\partial_{x_k} u + c(x)\,u$, for which `ellipticOp_le_of_isMinOn` and `lem_max_pr` hold.

---

### 5. Omitted boundedness, joint continuity, and uniform $t \to 0^+$ control in Lemma 4.1 (`MultitermL1_apostR3.tex:588–595`)

- **Source text**: Lemma 4.1 (`L588–595`) assumes only pointwise-in-$t$ spatial regularity $v(\cdot, t) \in C^2(\Omega)$ ($t > 0$) and pointwise-in-$x$ temporal regularity $v(x, \cdot) \in W^{1,\infty}(\varepsilon, t)$ with $\lim_{t \to 0^+} v(x, t) \ge 0$ for each $x \in \Omega$, without stating boundedness of $\Omega$, joint continuity of $v$ on $\overline{\Omega} \times (0, T]$, or uniform lower-limit control as $t \to 0^+$ on $\overline{\Omega}$ (and note `L612` in the Section 4 proof also writes $D_t^\alpha$ instead of $D_t^{\bar\alpha}$).
- **Issue**: Even when $\Omega$ is bounded and every pointwise-in-$x$ and pointwise-in-$t$ hypothesis holds, failure of uniform control near $(x, t) = (0, 0)$ (boundary corner concentration) permits a negative interior value despite $(D_t^1 - \partial_x^2)v = 0$, nonnegative initial data, and nonnegative boundary values on $\partial\Omega \times [0, T]$.
- **Compiling counterexample**: `Papers.arxiv_2202_13357.lem_max_pr_pointwise_reg_counterexample` (`Papers/arxiv_2202_13357/LinfWitnesses.lean`) takes $\Omega = (0, 1)$, $T = 1$, $\alpha_1 = 1$, $q_1 = 1$, $a_1 = 1$, $b_1 = 0$, $c = 0$, $\lambda = 0$, and the shifted heat-kernel derivative
  $$v(x, t) = \begin{cases} 16 & (t \le 0), \\ 16 - x t^{-3/2} e^{-x^2/(4t)} & (t > 0). \end{cases}$$
  It proves all pointwise regularity, initial ($v(x, 0) = 16 \ge 0$), boundary ($v|_{\{0,1\} \times [0,1]} \ge 0$), limit ($\lim_{t \to 0^+} v(x, t) = 16$ for all $x \in (0, 1)$), and PDE ($(D_t^1 - \partial_x^2)v = 0$) hypotheses, while $v(1/4, 1/64) = 16 - 128 e^{-1} < 0$.
- **Formalization**: `Papers.arxiv_2202_13357.lem_max_pr_of_timeLimZero` (`Papers/arxiv_2202_13357/LinfMaxPrinciple.lean`) requires bounded $\Omega$, joint continuity on $\overline{\Omega} \times (0, T]$, and uniform lower-limit control $\forall \varepsilon > 0,\,\exists \delta > 0,\,\forall x \in \overline{\Omega},\,\forall t \in (0, \delta),\, v(x, t) > -\varepsilon$; `Papers.arxiv_2202_13357.lem_max_pr` assumes joint continuity on $\overline{\Omega} \times [0, T]$.

---

### 6. Proof typos in Appendix Lemma A.2 (`MultitermL1_apostR3.tex`, Appendix A)

- **Source text**: In Lemma A.2 and its contour-integral proof:
  1. The statement prints `-\lambda t^\alpha_1` in place of `-\lambda t^{\alpha_1}`.
  2. The first contour integral writes the contour radius as $R_m$ instead of $r$ defined immediately below.
  3. Shrinking the contour asserts $\alpha_1 \pi < \pi$, even though Eq. (1.2) (`L101–103`) allows $\alpha_1 = 1$.
  4. The proof writes the denominator of $\frac{e^{i\beta\pi}}{s + \xi} - \frac{e^{-i\beta\pi}}{s + \bar\xi}$ as $s^2 + \xi^2$ instead of $\lvert s + \xi \rvert^2 = (s + \xi)(s + \bar\xi) = s^2 + 2 s\,\mathrm{Re}\,\xi + \lvert \xi \rvert^2$ (note $\xi \notin \mathbb{R}$ in general, so $\xi^2$ is not even real).
- **Formalization**: The statement of Lemma A.2 holds unconditionally for all $0 < \alpha_\ell < \dots < \alpha_1 \le 1$ and $1 < \beta < 1 + \alpha_1$. In `Papers.arxiv_2202_13357.lem_beta_gt_one` and `multinomialMittagLeffler_neg_rpow_pos_of_one_lt` (`Papers/arxiv_2202_13357/Appendix.lean`), it is proved across the full range $0 < \alpha_1 \le 1$ via Riemann–Liouville fractional integration of the nonnegative order-$1$ multinomial Mittag-Leffler kernel.

## Source & Attribution

- **Title**: *A Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion Equations*
- **Author(s)**: Natalia Kopteva, Martin Stynes
- **Copyright**: Copyright © 2022 Natalia Kopteva, Martin Stynes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13357v2 (`arXiv:2202.13357v2`); DOI: https://doi.org/10.1007/s10915-022-01936-2; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, lemma, proposition, corollary, benchmark check, non-vacuity witness, and counterexample in `Papers/arxiv_2202_13357/` and its supporting `PaperLib/` libraries is formally proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All analytical results in Sections 1–5 and Appendix A of `MultitermL1_apostR3.tex` are formalized faithfully in namespace `Papers.arxiv_2202_13357`, including sharp statement repairs (with compiling counterexamples) for the elliptic operator sign, Section 4 comparison regularity, and $\mu_m > 0$ convergence condition documented in `## Formalization Notes`. The empirical numerical plot figures in the paper (Figure 1 and Figures 3–10) illustrate computed discretizations and are not executed as floating-point runs, while the adaptive algorithm of Figure 2 and all example data/domain hypotheses of Examples 5.1–5.6 (including the weak 1D Dirichlet Laplacian on $(0, \pi)$) are formalized.

## Module Architecture

### Paper Formalization (`Papers.arxiv_2202_13357`)

- `Papers/arxiv_2202_13357.lean`: Umbrella entry module re-exporting all 13 submodules.
- `Papers/arxiv_2202_13357/Defs.lean`: Fractional/integer derivative bridge `timeFracDeriv`, multiterm operator `multitermCaputoDeriv`, temporal regularity predicates (`HasLeftContWeakDerivOn`, `TimeBoundedLipOn`, `TimeLimZeroLipOn`, `TimeContLipOn`), `pdeResidual`, and `ellipticOp`.
- `Papers/arxiv_2202_13357/IVPComparison.lean`: Section 2.1–2.2 regularity closure, weakened Hölder/boundedness Marchaud Caputo integrability criteria (Remark 2.1, Remark 2.2), tilted-minimum principle, comparison theorems (Lemma 2.3, Corollary 2.4), and IVP uniqueness (`ivp_unique`).
- `Papers/arxiv_2202_13357/IVPLowerBound.lean`: Section 2.2 Mittag-Leffler lower bound (Theorem 2.5), single-term sharpness, and small-time difference-quotient asymptotics (Remark 2.6).
- `Papers/arxiv_2202_13357/ConstantCoeffKernel.lean`: Section 2.3 multinomial Mittag-Leffler symmetry (Remark 2.8), nonnegativity for $\beta \le 1$ (Lemma 2.9 with $\mu_m = 0$ divergence counterexample), Volterra kernel `constCoeffKernel`, and integral equation `constCoeffZeroInitSoln_volterra` (Eq. (2.7), Remark 2.10).
- `Papers/arxiv_2202_13357/ConstantCoeffIVP.lean`: Section 2.3 $C^1[0, T]$ differential solution (`constCoeffIVPSoln_contDiff`) and uniqueness (`constCoeffIVPSoln_unique`) for constant-coefficient multiterm IVPs.
- `Papers/arxiv_2202_13357/SpecialAlphaOneIVP.lean`: Section 2.4 variable-coefficient existence and uniqueness in $C^1[0, T]$ for $\alpha_1 = 1$, $q_1 > 0$ via Fredholm alternative on Eq. (2.8) (`lem_special`, `lem_special_unique_timeContLipOn`).
- `Papers/arxiv_2202_13357/L1Scheme.lean`: Section 5 temporal meshes (`IsTemporalMesh`, `gradedMesh`, `uniformMesh`), piecewise-linear interpolant (`piecewiseLinearInterp`), backward differences (`deltaT`, `discreteTimeDeriv`), L1 residual identities (`l1_residual_*`, `l1_q1_deriv_interp*`), adaptive algorithm acceptance theorem (`IsAdaptiveAcceptedMesh`, `adaptive_mesh_res_le`), Examples 5.1–5.6 (`exa1`–`exa6*`), and weak 1D Dirichlet Laplacian `negLaplacian1D` on $W^{1,2}_0(0, \pi)$ with Poincaré coercivity.
- `Papers/arxiv_2202_13357/L2Estimates.lean`: Section 3 Hilbert-space Cauchy–Schwarz inequality (Lemma 3.1), $L_2(\Omega)$ differential inequality (`norm_error_deriv_add_le_residual`), $L_2(\Omega)$ barrier error bound (`the_L2`, `the_L2_of_timeLimZeroLipOn`) with joint non-vacuity witness (`the_L2_exa4_joint_witness`), $\mathcal{R}_0$ estimator (`cor_L2boundEE0_ennreal`, `cor_L2boundEE0`), and inverse-operator bound (`cor1_L2`, `cor1_L2_constCoeff`, `cor1_L2_of_alpha_one`).
- `Papers/arxiv_2202_13357/L2HypergeometricBounds.lean`: Section 3 Gauss hypergeometric formulas (Eq. (3.4), Eq. (3.5)), auxiliary function `rhoI` (Eq. (3.7)), barrier `EE1`, estimator `R1`, and `cor_L2boundEE1*` (including $\alpha_1 = 1$ reduction).
- `Papers/arxiv_2202_13357/LinfMaxPrinciple.lean`: Section 4 algebraic closure of `TimeLimZeroLipOn`, interior local-minimum elliptic sign (`ellipticOp_le_of_isMinOn`), and IBVP comparison principle (`lem_max_pr_of_timeLimZero`, `lem_max_pr`).
- `Papers/arxiv_2202_13357/LinfEstimates.lean`: Section 4 $L_\infty(\Omega)$ residual and barrier error bounds (`the_Linf_of_timeLimZeroLipOn`, `the_Linf`, `cor_LinfBoundEE0*`, `cor_LinfBoundEE1*`, `cor1_Linf*`).
- `Papers/arxiv_2202_13357/LinfWitnesses.lean`: Section 4 joint non-vacuity witness (`the_Linf_joint_witness`) and compiling formalization notes counterexamples (`elliptic_pos_sign_counterexample`, `lem_max_pr_pointwise_reg_counterexample`).
- `Papers/arxiv_2202_13357/Appendix.lean`: Appendix A sign-switching fractional power sum (`lem_S_existsUnique_root`, `lem_S_unique_root`), positivity of the multinomial Mittag-Leffler function for $\beta > 1$ (`lem_beta_gt_one`, `lem_beta_gt_one_rev`), and homogeneous IVP existence/nonnegativity (`homogIVPSoln*`, `lem_IVPhomog*`, `exists_twoTerm_homogIVP_witness`).

### Reusable Library Foundations (`PaperLib`)

- `PaperLib.Analysis.SpecialFunctions.MarchaudCaputo`: Marchaud integration-by-parts Caputo derivative `MeasureTheory.marchaudCaputoZeroDeriv` for $\alpha \in (0, 1)$, integrability criteria (`W^{1,\infty}_{\mathrm{loc}}`, Hölder, $L_\infty$), IBP agreement with `MeasureTheory.caputoDeriv`, tilted-extremum inequality, Hilbert Cauchy–Schwarz inequality, and Mittag-Leffler eigenfunction evaluation.
- `PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Basic`: Real multinomial Mittag-Leffler function `Real.multinomialMittagLeffler`, kernel `Real.multinomialMittagLefflerKernel`, symmetries, tuple/graded convergence, Li–Liu–Yamamoto parameter-shift identity, Laplace transform, and Bazhlekova's Theorem 3.2 complete monotonicity and nonnegativity.
- `PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Resolvent`: Riemann–Liouville resolvent identities, Volterra convolution equations, and verification of the multi-term homogeneous Caputo ODE.
- `PaperLib.Analysis.IntegralEquation.WeaklySingularVolterra`: Weakly singular Volterra integral operators on $C([a, b], \mathbb{R})$ (`MeasureTheory.weaklySingularVolterraCLM`), Arzelà–Ascoli compactness, and Fredholm alternative unique solvability.

## Paper Correspondence Summary

| Source item (`MultitermL1_apostR3.tex`) | Formalized declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (1.4), Eq. (1.6), Eq. (2.1), Eq. (2.2) | `timeFracDeriv`, `multitermCaputoDeriv`, `TimeContLipOn` | Shared core in `Defs.lean` |
| Remark 2.1, Remark 2.2 | `marchaudCaputoZeroIntegrable_of_weakerHolder`, `TimeLimZeroLipOn`, `marchaudCaputoZeroIntegrable_of_{essBounded,limZero_holder}` | `Defs.lean`, `IVPComparison.lean` |
| Lemma 2.3, Corollary 2.4, IVP uniqueness | `lem_v0w0_le`, `lem_v0w0`, `cor_wnotcont_le`, `cor_wnotcont`, `ivp_unique` | `IVPComparison.lean` |
| Theorem 2.5, Remark 2.6 | `qMin`, `thm_wlowerbound{_term,_sharp_singleTerm}`, `rem_w_deriv_{sandwich,tendsto,slope_bigO}` | `IVPLowerBound.lean` |
| Definition 2.7, Remark 2.8, Eq. (2.6) | `Real.multinomialMittagLeffler`, `rem_Esymm`, `Real.multinomialMittagLefflerKernel` | `Basic.lean`, `ConstantCoeffKernel.lean` |
| Lemma 2.9 | `lem_beta_lt_one`, `not_summable_multiML_of_mu_zero` | Requires `0 < μ_j`; counterexample at `μ_2 = 0` (`## Formalization Notes`) |
| Eq. (2.7), Remark 2.10 | `constCoeffZeroInitSoln*`, `constCoeffIVPSoln_contDiff`, `constCoeffIVPSoln_unique` | `ConstantCoeffKernel.lean`, `ConstantCoeffIVP.lean` |
| Lemma 2.11, Eq. (2.8) | `lem_special`, `lem_special_unique_timeContLipOn` | Includes `1 / Γ(1 - α_i)` normalization (`## Formalization Notes`) |
| Lemma 3.1, Eq. (3.2), Theorem 3.2 | `lem_aux`, `norm_error_deriv_add_le_residual`, `the_L2`, `the_L2_of_timeLimZeroLipOn`, `the_L2_exa4_joint_witness` | `L2Estimates.lean` |
| Corollary 3.3, Corollary 3.5 | `R0`, `EE0`, `cor_L2boundEE0{_ennreal}`, `cor1_L2{_constCoeff,_of_alpha_one}` | `L2Estimates.lean` |
| Eq. (3.4), Eq. (3.5), Eq. (3.7), Corollary 3.4 | `hypergeometric_2F1_{deriv,one}`, `rhoI*`, `EE1*`, `R1*`, `cor_L2boundEE1*` | Exact `(1 - s)^{1 - α_i}` exponent (`## Formalization Notes`) |
| Lemma 4.1 (Section 4) | `ellipticOp_le_of_isMinOn`, `lem_max_pr_of_timeLimZero`, `lem_max_pr`, `elliptic_pos_sign_counterexample`, `lem_max_pr_pointwise_reg_counterexample` | Repairs elliptic sign and boundedness/joint-continuity hypotheses (`## Formalization Notes`) |
| Theorem 4.2 & $L_\infty$ corollaries | `the_Linf{_of_timeLimZeroLipOn,_joint_witness}`, `cor_LinfBoundEE0*`, `cor_LinfBoundEE1*`, `cor1_Linf*` | `LinfEstimates.lean`, `LinfWitnesses.lean` |
| Eq. (5.1), Figure 2, Examples 5.1–5.6 | `piecewiseLinearInterp`, `l1_residual_*`, `l1_q1_deriv_interp*`, `IsAdaptiveAcceptedMesh`, `adaptive_mesh_res_le`, `exa1`–`exa6*`, `negLaplacian1D*` | `L1Scheme.lean` |
| Lemma A.1, Lemma A.2, Lemma A.3 | `lem_S_{existsUnique_root,unique_root}`, `lem_beta_gt_one{_rev}`, `lem_IVPhomog{_of_pos_lead}`, `exists_twoTerm_homogIVP_witness` | `Appendix.lean` |
