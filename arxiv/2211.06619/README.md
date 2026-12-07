# Formalization of *Fast Iterative Algorithms for Blind Phase Retrieval: A survey*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fast Iterative Algorithms for Blind Phase Retrieval: A survey*
- **Author(s)**: Huibin Chang, Li Yang, Stefano Marchesini
- **Copyright**: Copyright © 2022 the author(s) (retained under the source license)
- **Source**: [arXiv:2211.06619](https://arxiv.org/abs/2211.06619) (`arXiv:2211.06619v1`, 2022-11-12)
- **Source Paper License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and adapted material are provided without warranties as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its mathematical definitions, equations, and proofs, and supplying verified counterexamples and repairs for typographical and sign discrepancies. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside in `namespace Papers.arxiv_2211_06619` and formalize every mathematical definition, bilinear/linear operator formulation, data-fidelity metric, Poisson maximum-likelihood equivalence, proximal mapping, smoothness and Lipschitz estimate, operator-splitting/first-order/second-order/subspace algorithm, optimality and descent theorem, convex lifting/spectral projection subproblem, domain-decomposition gluing theorem (capturing the overlapping scan lattice and two-subdomain partition geometry of Figures 1 and 2 via `witnessPatch` and `dd_glue_iff`), and scaling/periodic ambiguity result across Sections 2, 3, 4.2.2, and 5 of `main_arxiv.tex` (`arXiv:2211.06619v1`).

## Module Map

| Survey section(s) | Main mathematical topics | Lean module |
| :--- | :--- | :--- |
| Reused harmonic analysis | Unitary cyclic DFT, Parseval–Plancherel, cyclic convolution | [CyclicPlancherel.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/CyclicPlancherel.lean) |
| Reused conic optimization | Hermitian PSD cone projection `posPart` and eigendecomposition formula | [HermitianSpectralProjection.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/HermitianSpectralProjection.lean) |
| Sec 2.1 | Cases I–II bilinear forward operators (ptychography/CDI, Fourier ptychography), adjoints, normal operators | [BilinearOperators.lean](Papers/arxiv_2211_06619/BilinearOperators.lean) |
| Sec 2 (Eq. (1)), 2.1, 4.2.2, 5 | Cases III–IV bilinear forward operators (FROG/SHG-FROG, convolutional PR), adjoints, normal operators, scaling/periodic ambiguities, coded ptychography, 3-frame witness | [FROGConvolutionalAndCoded.lean](Papers/arxiv_2211_06619/FROGConvolutionalAndCoded.lean) |
| Sec 2 (Eq. (2)), 2.2 (Eq. (14), Def. 1, Eqs. (16)–(17)) | AGM/IPM/IGM metrics, Poisson likelihood MLE equivalence, `complexProxSet` / Moreau–Yosida resolvent, AGM/IPM/IGM proximal maps | [MetricsAndProximal.lean](Papers/arxiv_2211_06619/MetricsAndProximal.lean) |
| Sec 2.2 (Eqs. (18)–(20)) | Smooth Truncated AGM, global differentiability, gradient Lipschitz constant `max 1 ((1 - ε) / ε)`, closed-form proximal map | [SmoothTruncatedAGM.lean](Papers/arxiv_2211_06619/SmoothTruncatedAGM.lean) |
| Sec 3.1–3.2 | Constraint sets, `modulusProj` metric projection, Tikhonov/ptychography subsolvers, AP/DR/RAAR, ePIE and rPIE updates | [AlternatingProjection.lean](Papers/arxiv_2211_06619/AlternatingProjection.lean) |
| Sec 3.3 | $\ell^\infty$-ball projection, PHeBIE partial Lipschitz bounds and sufficient descent, PHeBIE Step 2 projection optimality, proximal ptychography variant | [ProximalAlgorithms.lean](Papers/arxiv_2211_06619/ProximalAlgorithms.lean) |
| Sec 3.4 | Penalized AGM/IPM, prior-penalized BPR objective, augmented Lagrangian ADMM Steps 1–4, fixed-point ADMM slice-subspace characterization | [ProximalADMM.lean](Papers/arxiv_2211_06619/ProximalADMM.lean) |
| Sec 3.5 | Subspace convolutional PR lifting, hyperbolic constraint convexity, $H$-/$M$-subproblem linear systems, $H'$-/$M'$-PSD projections, dual Hermitianity | [ConvexLifting.lean](Papers/arxiv_2211_06619/ConvexLifting.lean) |
| Sec 3.6 | Exact AGM/IPM/IGM gradients, GN/LM/Marquardt/GGN operators, adaptive damping, repaired Newton/GN/LM step | [SecondOrderMethods.lean](Papers/arxiv_2211_06619/SecondOrderMethods.lean) |
| Sec 3.7 | Polak–Ribière NLCG & exact degree-8 line search, 2-subdomain DD (nonblind and blind) with Fourier support constraint, multigrid Parseval equivalence | [SubspaceAndDomainDecomp.lean](Papers/arxiv_2211_06619/SubspaceAndDomainDecomp.lean) |
| Umbrella export | Re-exports all ten modules | [arxiv_2211_06619.lean](Papers/arxiv_2211_06619/) |

## Formalization Notes

The following twelve typographical, sign, or domain discrepancies were identified in the compiled LaTeX source (`main_arxiv.tex`, `arXiv:2211.06619v1`). Each entry cites the exact compiled location, summarizes the mathematical discrepancy, and records the compiling standard-Lean-axioms counterexample and repaired declarations:

1. **Case IV adjoint and normal operators omit cyclic index reflection** (`main_arxiv.tex:197,208,220,231`, Eqs. (9)–(12), `arXiv:2211.06619v1`): For convolutional phase retrieval ($A_w u = w \circledast u$ or $\mathcal F(w \circledast u)$), the printed adjoints $\mathrm{conj}(w) \circledast z$ (resp. $\mathrm{conj}(w) \circledast \mathcal F^{-1} z$) and normal operators $\mathrm{conj}(w) \circledast w \circledast u$ omit the cyclic index reflection $k \mapsto -k \pmod L$ on the conjugated filter; exact inner-product adjunction requires $w^\#(k) := \overline{w(-k)}$.
   - Counterexamples: `Papers.arxiv_2211_06619.erratum1_conv_adjoint_counterexample`, `Papers.arxiv_2211_06619.erratum1_conv_normal_counterexample`, and `Papers.arxiv_2211_06619.erratum1_fourierConv_adjoint_counterexample` (`FROGConvolutionalAndCoded.lean`, on `ZMod 3`).
   - Repaired declarations: `conjReflect`, `convAw_adjoint`, `convAu_adjoint`, `convAw_normal`, `convAu_normal`, `fourierConvAw_adjoint`, `fourierConvAu_adjoint`, `fourierConvAw_normal`, `fourierConvAu_normal`.
2. **IGM proximal cubic solver places `/ 3` inside `\arccos`** (`main_arxiv.tex:291`, Eq. (17), `arXiv:2211.06619v1`): In the negative-discriminant ($D(t) < 0$) trigonometric branch of $\varpi_\beta(|z|)(t)$, the printed expression $\cos(\arccos(\theta(t)/3))$ cancels to $\theta(t)/3$ rather than $\cos(\frac{1}{3}\arccos\theta(t))$ as required by Viète's triple-angle identity.
   - Counterexample: `Papers.arxiv_2211_06619.erratum2_igm_cubic_counterexample` (`MetricsAndProximal.lean`, `β = 1`, `f = 2`, `z = 1`, `D = -1/16 < 0`).
   - Repaired declarations: `igmRadius`, `igmRadius_cubic_eq_zero`, `igmRadius_isMinOn`, `proxIGM_mem_complexProxSet`.
3. **ST-AGM proximal threshold omits grouping parentheses** (`main_arxiv.tex:326`, Eq. (20), `arXiv:2211.06619v1`): The inner-branch condition prints $|y(j)| < \epsilon - \frac{1-\epsilon}{\beta}\sqrt{f(j)}$ instead of $|y(j)| < \big(\epsilon - \frac{1-\epsilon}{\beta}\big)\sqrt{f(j)}$.
   - Counterexample: `Papers.arxiv_2211_06619.erratum3_stagm_prox_counterexample` (`SmoothTruncatedAGM.lean`, `ε = 1/2`, `β = 2`, `f(0) = 1/16`, `y(0) = 1/8`).
   - Repaired declarations: `stAgmProxRadius`, `stAgmProxRadius_isMinOn`, `proxSTAGM_mem_complexProxSet`.
4. **AP Step 2 evaluates $\widehat{\mathcal P}_1$ at $\Psi^k$ instead of $\widehat\Psi^k$** (`main_arxiv.tex:425`, Section 3.1, `arXiv:2211.06619v1`): Step (2) prints $\Psi^{k+1} = \widehat{\mathcal P}_1(\Psi^k)$ rather than $\Psi^{k+1} = \widehat{\mathcal P}_1(\widehat\Psi^k)$, leaving the update independent of Step (1).
   - Counterexample: `Papers.arxiv_2211_06619.erratum_ap_step2_literal_counterexample` (`AlternatingProjection.lean`, on the 3-frame ptychographic witness).
   - Repaired declarations: `apStepStandard`, `isMinOn_modulusProj`.
5. **PHeBIE Step 1 applies $\mathcal F^{-1}$ to the full residual instead of $\Psi_j^k$** (`main_arxiv.tex:578-579`, Eq. (32), `arXiv:2211.06619v1`): Both updates print $\mathcal F^{-1}(w^k \circ \mathcal S_j u^k - \Psi_j^k)$ (and with $w^{k+1}$) rather than $w^k \circ \mathcal S_j u^k - \mathcal F^{-1}\Psi_j^k$, which is the true partial gradient of Eq. (22).
   - Counterexample: `Papers.arxiv_2211_06619.erratum_phebie_step1_gradient_counterexample` (`ProximalAlgorithms.lean`, at the exact zero-loss global minimizer on `ZMod 2`/`ZMod 4`).
   - Repaired declarations: `ptychoGradW`, `ptychoGradU`, `phebieStepW`, `phebieStepU`, `phebie_step1_w_descent`, `phebie_step1_u_descent`.
6. **ADMM Step 3 radial gradient projection omits $|z^+(t)|$** (`main_arxiv.tex:745,748`, Eqs. (45) and (46), `arXiv:2211.06619v1`): In the 1D radial minimization over $\rho(t) \ge 0$, the penalty term $\frac{\beta}{2}(\rho - |z^+(t)|)^2$ contributes $-\beta |z^+(t)|$ to the gradient, whereas Eqs. (45) and (46) print $-\beta z^+(t)$ without the absolute value.
   - Counterexample: `Papers.arxiv_2211_06619.erratum_admm_step3_abs_zplus_counterexample` (`ProximalADMM.lean`, `ε = 1`, `f = 1`, `β = 2`, `δ = 1/4`, `z⁺ = -1`).
   - Repaired declarations: `pipmGradProjStep`, `pagmGradProjStep`, `hasDerivAt_pipmRadialObj`, `hasDerivAt_pagmRadialObj`, `admmStep3Radial_mem_complexProxSet`.
7. **Subspace convolutional PR factor $1/\sqrt{n}$ vs $1/n$** (`main_arxiv.tex:813`, Eq. (51), `arXiv:2211.06619v1`): With normalized DFT $\mathcal F$ and $\hat{\mathbf B} := \sqrt{n}\mathcal F\mathbf B$, $\hat{\mathbf C} := \sqrt{n}\mathcal F\mathbf C$, the squared-modulus convolution identity reads $f^{Cov} = \frac{1}{n}|\hat{\mathbf B}\bm h \circ \hat{\mathbf C}\bm m|^2$ (matching Eq. (52) on line 818), whereas line 813 prints $\frac{1}{\sqrt{n}}$.
   - Counterexamples: `Papers.arxiv_2211_06619.convPR_template_factor_discrepancy` (for all $N \ge 2$) and `Papers.arxiv_2211_06619.subspaceConvPRWitness_lift_and_feasible` (`ConvexLifting.lean`).
   - Repaired declarations: `convPR_lift_eq`, `convPR_template_eq_lift`.
8. **Hyperbolic constraint set $\mathscr C$ omits $v_2(l) \ge 0$** (`main_arxiv.tex:838`, Section 3.5, `arXiv:2211.06619v1`): Line 838 defines $\mathscr C := \{(\bm v_1, \bm v_2) : \bm v_1(l)\bm v_2(l) \ge \bar f(l),\ \bm v_1(l) \ge 0\}$, omitting $\bm v_2(l) \ge 0$. Whenever $\bar f(l_0) = 0$ at any frequency $l_0$, $(0, -1)$ and $(1, 0)$ belong to the one-sided set while their midpoint $(1/2, -1/2)$ violates $v_1 v_2 \ge 0$, so $\mathscr C$ fails to be convex (though the two definitions coincide when $\bar f(l) > 0$ everywhere).
   - Counterexamples: `Papers.arxiv_2211_06619.not_convex_hyperbolicSetOneSided_of_exists_eq_zero` and `Papers.arxiv_2211_06619.not_convex_hyperbolicSetOneSided_zero` (`ConvexLifting.lean`).
   - Repaired declarations: `hyperbolicSet`, `convex_hyperbolicSet`, `hyperbolicSetOneSided_eq_of_pos`, `convex_sdpFeasibleSet`.
9. **SDP $H$- and $M$-subproblem optimality sign $+\beta_2(\bm H' - \Lambda_3) - \mathbf I$ vs $+\beta_2(\bm H' + \Lambda_3) - \mathbf I$** (`main_arxiv.tex:875,883`, Section 3.5, `arXiv:2211.06619v1`): Setting the gradient of the augmented Lagrangian (lines 867–870) with respect to $\bm H$ to zero moves $-\beta_2 \Lambda_3 - \beta_2(\bm H' - \bm H)$ to $+\beta_2(\bm H' + \Lambda_3)$ on the right-hand side (and symmetrically $+\beta_2(\bm M' + \Lambda_4)$ for $\bm M$), whereas lines 875 and 883 print $-\Lambda_3$ and $-\Lambda_4$.
   - Counterexample: `Papers.arxiv_2211_06619.erratum_sdp_H_subproblem_sign_counterexample` (`ConvexLifting.lean`, `β₁ = β₂ = 1`, `A 0 = I₁`, `v₁ = 0`, `Λ₁ = 0`, `H' = 0`, `Λ₃ = I₁`).
   - Repaired declarations: `sdpHSubproblemRHS`, `sdpHSubproblemSol`, `isMinOn_sdpHSubproblemSol`, `eq_sdpHSubproblemSol_of_isMinOn`.
10. **SDP $M'$-subproblem multiplier index $\Lambda_3$ instead of $\Lambda_4$** (`main_arxiv.tex:913,917`, Eq. (56), `arXiv:2211.06619v1`): Because the augmented Lagrangian couples $\bm M' - \bm M$ via $\Lambda_4$ (line 860), the $M'$-subproblem projects $\bm M - \Lambda_4$ onto $\mathbb H_+$, whereas lines 913 and 917 print $\bm M - \Lambda_3$.
    - Counterexample: `Papers.arxiv_2211_06619.erratum_sdp_MPrime_subproblem_counterexample` (`ConvexLifting.lean`, `M = I₁`, `Λ₃ = 0`, `Λ₄ = 2 I₁`).
    - Repaired declarations: `isMinOn_sdpMPrimeSubproblem`, `sdpMPrimeSubproblemSol_eq_unitary_mul_diagonal`.
11. **Second-order Newton / Gauss–Newton / LM step prints $H^{-1}(u^k - \nabla \mathcal Q(u^k))$ instead of $u^k - H^{-1}\nabla \mathcal Q(u^k)$** (`main_arxiv.tex:963,1011-1012,1020`, Section 3.6, `arXiv:2211.06619v1`): Solving $\nabla_u^2 \mathcal Q(u^k)(u^{k+1} - u^k) = -\nabla_u \mathcal Q(u^k)$ (line 959) yields $u^{k+1} = u^k - H^{-1}\nabla_u \mathcal Q(u^k)$, whereas lines 963, 1011–1012, and 1020 place $u^k$ inside $H^{-1}(\cdot)$, scaling iterates away from nonzero stationary global minimizers whenever $H \ne I$.
    - Counterexample: `Papers.arxiv_2211_06619.erratum_newton_step_counterexample` (`SecondOrderMethods.lean`, `A = 2 • id`, `f = 4`, `u₀ = 1`, `H = 4 • id`).
    - Repaired declarations: `repairedSecondOrderStep`, `repairedSecondOrderStep_spec`, `repairedSecondOrderStep_fixed_of_zero`.
12. **IGM Gauss–Newton step equates $\nabla_u \mathcal Q_{\mathrm{IGM}}(u)$ with $\bm J_{\mathrm{IGM}}^*(u)\bm r_{\mathrm{IGM}}(u)$** (`main_arxiv.tex:973,1000,1011-1012`, Section 3.6, `arXiv:2211.06619v1`): With $\nabla_u \mathcal Q_{\mathrm{IGM}}(u) = 2 A_w^*((|A_w u|^2 - f) \circ A_w u)$ (line 973) and $\bm J_{\mathrm{IGM}}(u) = \mathrm{diag}(\mathrm{conj}(A_w u)) A_w$ (line 1000), exact differentiation gives $\nabla_u \mathcal Q_{\mathrm{IGM}}(u) = 2\,\bm J_{\mathrm{IGM}}^*(u)\bm r_{\mathrm{IGM}}(u)$ (`jacIGM_adjoint_resIGM`), so substituting $\bm J^*(u^k)\bm r(u^k)$ for $\nabla_u \mathcal Q(u^k)$ in lines 1012 and 1020 differs by a factor of $2$ in the IGM case away from stationary points.
    - Counterexample: `Papers.arxiv_2211_06619.erratum_igm_gauss_newton_grad_factor_counterexample` (`SecondOrderMethods.lean`, `A = id`, `f = 0`, `u = 1` on `EuclideanSpace ℂ (Fin 1)`).
    - Repaired declarations: `gradIGM`, `jacIGM_adjoint_resIGM`, `repairedSecondOrderStep`.
