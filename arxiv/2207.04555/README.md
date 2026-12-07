# Decentralized Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches (`arXiv:2207.04555`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, spectral lemmas, primal-dual and dual algorithms, Chebyshev polynomial preconditioning bounds, and linear convergence rate guarantees from Rogozin, Yarmoshik, Kopylova, and Gasnikov (`arXiv:2207.04555`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Lemma 1 (Section 2, `main.tex`, lines 90–96)

#### Note

Lemma 1 of `arXiv:2207.04555` (`main.tex`, Section 2, lines 90–96) states that for any two matrices $P$ and $Q$ satisfying $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$,

$$\sigma_{\max}(P \otimes I + I \otimes Q) = \sigma_{\max}(P) + \sigma_{\max}(Q), \qquad \sigma_{\min}^+(P \otimes I + I \otimes Q) = \min\{\sigma_{\min}^+(P), \sigma_{\min}^+(Q)\}.$$

Without requiring $P$ and $Q$ to be nonzero symmetric positive semidefinite matrices (in particular, in line 98 of the proof the singular value decompositions $P = U_P \Sigma_P V_P^\top$ and $Q = U_Q \Sigma_Q V_Q^\top$ require $U_P = V_P$ and $U_Q = V_Q$ so that $(U_P^\top \otimes U_Q^\top)(P \otimes I + I \otimes Q)(V_P \otimes V_Q) = \Sigma_P \otimes I + I \otimes \Sigma_Q$, and $P, Q \ne 0$ ensures nonempty dimensions and nonempty positive spectra so that $\sigma_{\min}^+$ is well-defined), the identities do not hold in general:

1. **Non-symmetric matrices**: Taking
   $$P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix},$$
   both matrices satisfy $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$, $\sigma_{\max}(P) = \sigma_{\max}(Q) = 1$, and $\sigma_{\min}^+(P) = \sigma_{\min}^+(Q) = 1$, whereas
   $$\sigma_{\max}(P \otimes I_2 + I_2 \otimes Q) \le \sqrt{3} < 2 = \sigma_{\max}(P) + \sigma_{\max}(Q).$$
2. **Symmetric indefinite matrices**: Taking
   $$P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix},$$
   both matrices are symmetric with $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$ and $\sigma_{\max}(P) = \sigma_{\max}(Q) = 1$, whereas
   $$\sigma_{\max}(P \otimes I_2 + I_2 \otimes Q) = 1 \ne 2 = \sigma_{\max}(P) + \sigma_{\max}(Q).$$

In Sections 4–6 of the paper, Lemma 1 is applied exclusively to nonzero symmetric positive semidefinite Gram matrices $B^\top B$ and $W^2$ (both having nontrivial kernels), where these hypotheses hold (`singularMin_eq_zero_iff_exists_ker` connects $\sigma_{\min}(S) = 0$ to nontrivial kernels).

#### Formalized Counterexamples and Amended Statements

- Counterexamples in `Papers/arxiv_2207_04555/SpectralKronecker.lean`:
  - `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_nonsymm`
  - `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_indef`
- Amended theorems (for nonzero symmetric positive semidefinite matrices $P, Q$ with nontrivial kernels) in `Papers/arxiv_2207_04555/SpectralKronecker.lean`:
  - `Papers.arxiv_2207_04555.kronecker_sum_symmMaxEig_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_symmMinPosEig_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_singularMax_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_singularMinPos_eq`

### Section 4 — Objective-Gap Bound and Chebyshev APDG (`main.tex`, lines 218–230)

1. **Infeasibility first-order term (`main.tex`, line 219)**: For affinely constrained optimization, $\nabla F(\mathbf{x}^*)$ need not vanish at the constrained optimum $\mathbf{x}^*$, so $\|\mathbf{x}^N - \mathbf{x}^*\| \le \varepsilon_x$ implies $F(\mathbf{x}^N) - F(\mathbf{x}^*) \le \|\nabla F(\mathbf{x}^*)\|\varepsilon_x + \frac{L}{2}\varepsilon_x^2$ by $L$-smoothness, rather than $\frac{L}{2}\varepsilon_x^2$ alone (which fails at infeasible $\mathbf{x}^N$; see `Papers.arxiv_2207_04555.primal_obj_gap_quadratic_counterexample`, where $F(\mathbf{x}) - F(\mathbf{x}^*) = 5/2 > 1/2 = \frac{L}{2}\varepsilon^2$). The repaired bound in `decentralizedAPDG_complexity`, `chebyshevAPDG_complexity`, and `chebyshevAPDGAdjoint_complexity` recovers $\frac{L}{2}\varepsilon^2$ whenever $\mathbf{A}\mathbf{x}^N = 0$.
2. **Chebyshev preconditioning without matrix square roots (`main.tex`, lines 223–230)**: `chebyshevAPDG_complexity` models the spectral square-root factorization $\widetilde{B}$ with $\widetilde{B}^\top \widetilde{B} = P_M(B^\top B)$, whereas `chebyshevAPDGAdjoint_complexity` explicitly formalizes the matrix-square-root-free adjoint-space reformulation $\mathbf{z}^k = \mathbf{A}^\top \mathbf{y}^k$ (`decentralizedAPDGAdjointSeq` applied to `chebyshevBlockGram`), using only $\mathbf{A}_{\mathrm{cheb}}^\top \mathbf{A}_{\mathrm{cheb}} = I_m \otimes P_M(B^\top B) + \gamma_*^2 P_K(W)^2 \otimes I_d$, and proves exact primal-iterate equivalence (`decentralizedAPDGAdjointSeq_eq`).

### Section 5 — Globally Dual Primal Recovery Threshold (`main.tex`, lines 262–268)

Under $\|\mathbf{y}\| \le 2 R_{\mathbf{y}}$, strong convexity and the primal recovery inequality $F(\mathbf{x}(\mathbf{y})) - F(\mathbf{x}^*) \le \langle \mathbf{y}, \nabla \Phi(\mathbf{y}) \rangle \le \|\mathbf{y}\| \|\nabla \Phi(\mathbf{y})\|$ yield $2\varepsilon$ when $\|\nabla \Phi(\mathbf{y})\| \le \varepsilon / R_{\mathbf{y}}$; the unscaled claim $F(\mathbf{x}(\mathbf{y})) - F(\mathbf{x}^*) \le \varepsilon$ can fail even when $\mathbf{y}^*, \mathbf{y} \in \operatorname{range}(\mathbf{A})$ satisfy $\|\mathbf{y}^*\| \le R_{\mathbf{y}}$, $\|\mathbf{y} - \mathbf{y}^*\| \le R_{\mathbf{y}}$, and $\|\mathbf{y}\| \le 2 R_{\mathbf{y}}$ (`Papers.arxiv_2207_04555.globallyDual_primal_recovery_counterexample`, attaining $3/2 > 1$). Tightening the dual-gradient threshold to $\varepsilon / (2 R_{\mathbf{y}})$ (`globallyDual_primal_recovery_of_grad_le`, `globallyDual_primal_recovery_of_obj_gap_le`) restores $F(\mathbf{x}(\mathbf{y})) - F(\mathbf{x}^*) \le \varepsilon$ without affecting the asymptotic convergence rates (`globallyDual_complexity`, `chebyshevGloballyDual_complexity`).

## Source & Attribution

- **Title**: *Decentralized Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches*
- **Author(s)**: Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov
- **Copyright**: Copyright © 2022 Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04555 (`arXiv:2207.04555v2`); DOI: https://doi.org/10.1007/978-3-031-22990-9_7; CCIS 1739, pp. 93–105, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All declarations are isolated inside `namespace Papers.arxiv_2207_04555` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries & Kronecker Sum Spectrum)**: Formalizes maximal/minimal positive eigenvalues and singular values, Rayleigh sandwich bounds, `singularMin_eq_zero_iff_exists_ker`, the repaired Kronecker sum spectral identities (`kronecker_sum_symmMaxEig_eq`, `kronecker_sum_symmMinPosEig_eq`, `kronecker_sum_singularMax_eq`, `kronecker_sum_singularMinPos_eq`) for nonzero symmetric positive semidefinite matrices with nontrivial kernels, and explicit counterexamples (`kronecker_lemma_counterexample_nonsymm`, `kronecker_lemma_counterexample_indef`) documented in `## Formalization Notes`.
- **Section 3 (Problem Statement & Consensus Lifting)**: Formalizes $\mu$-strongly convex $L$-smooth local objectives (`IsSmoothStronglyConvexObj`), graph-compatible mixing matrices (`IsMixingMatrix`) including the connected graph Laplacian (`lapMatrix_isMixingMatrix`), and the exact optimality equivalence (`lifted_problem_equiv_initial`) between $\min_{Bx=0} \sum_{i=1}^m f_i(x)$ and $\min_{\mathbf{W}\mathbf{x}=0, \mathbf{B}\mathbf{x}=0} F(\mathbf{x})$.
- **Section 4 (Primal Approach — APDG & Chebyshev Acceleration)**: Formalizes the saddle-point reformulation (`primalLagrangian`, `primal_kkt_iff_isMinOn`), stacked operator $\mathbf{A} = [\mathbf{B}; \gamma\mathbf{W}]$, Gram spectrum and optimal penalty scaling $\gamma_* = \sqrt{\lambda_{\min}^+(B^\top B)} / \lambda_{\min}^+(W)$ attaining $\chi(\mathbf{A}^\top\mathbf{A}) = \chi(B^\top B) + \chi^2(W)$, linear convergence of APDG (`decentralizedAPDG_complexity`) with the repaired objective-gap bound and counterexample (`primal_obj_gap_quadratic_counterexample`), Chebyshev polynomial preconditioning (`chebyshevAPDG_cond_le_twelve`, `chebyshevAPDG_complexity`), and the matrix-square-root-free adjoint-space reformulation (`chebyshevBlockGram`, `decentralizedAPDGAdjointSeq`, `decentralizedAPDGAdjointSeq_eq`, `chebyshevAPDGAdjoint_complexity`).
- **Section 5 (Globally Dual Approach — FGM & Algorithm 2)**: Formalizes the global Fenchel dual $\Phi(\mathbf{y}) = F^*(\mathbf{A}^\top\mathbf{y})$, $(\lambda_{\max}(\mathbf{A}^\top\mathbf{A})/\mu)$-smoothness and $(\lambda_{\min}^+(\mathbf{A}^\top\mathbf{A})/L)$-strong convexity on $\operatorname{range}(\mathbf{A})$, tightened primal recovery bounds (`globallyDual_primal_recovery_of_grad_le`, `globallyDual_primal_recovery_of_obj_gap_le`, and counterexample `globallyDual_primal_recovery_counterexample`), primal-space Algorithm 2 (`globallyDualAdjointSeq`) intertwining and complexity (`globallyDual_complexity`), and Chebyshev acceleration (`chebyshevGloballyDual_complexity`).
- **Section 6 (Locally Dual Approach — Null-Space Parametrization)**: Formalizes the orthonormal null-space basis $E$ of $\ker B$ (`nullSpaceBasisCLM`), reduced objectives $h_i(t) = f_i(Et)$ with improved conditioning $L_t / \mu_t \le L / \mu$, Hessian quadratic-form bounds, exact equivalence between the affinely constrained Fenchel conjugate $F^*_{[\mathbf{B}\mathbf{x}=0]}$ and $H^*$ (`locallyDual_constrainedConj_eq`), and Locally Dual FGM / Chebyshev-accelerated complexity (`locallyDual_complexity`, `chebyshevLocallyDual_complexity`) independent of $\chi(B^\top B)$.
- **Section 7 (Regularized Least-Squares Family & Concrete Network Witness)**: Formalizes the quadratic objective family $f_i(x) = \frac{1}{2}\|C_i x - d_i\|_2^2 + \frac{\theta}{2}\|x\|_2^2$ and instantiates a concrete 3-node connected path-graph network witness (`decentralized_affinely_constrained_joint_witness`) jointly satisfying Assumptions 3.1 and 3.2 and all hypotheses of the convergence theorems. Empirical plots and wall-clock runtime measurements from Section 7 are outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Lemma 1) | `Papers/arxiv_2207_04555/SpectralKronecker.lean` | `symmMaxEig`, `symmMinPosEig`, `symmPosCond`, `singularMax`, `singularMinPos`, `singularMin_eq_zero_iff_exists_ker`, `kronecker_sum_symmMaxEig_eq`, `kronecker_sum_symmMinPosEig_eq`, `kronecker_sum_singularMax_eq`, `kronecker_sum_singularMinPos_eq`, `kronecker_lemma_counterexample_nonsymm`, `kronecker_lemma_counterexample_indef` |
| Section 3 (Problem Statement, Assumptions 3.1–3.2) | `Papers/arxiv_2207_04555/ProblemFormulation.lean` | `StackedVec`, `IsSmoothStronglyConvexObj`, `IsMixingMatrix`, `lapMatrix_isMixingMatrix`, `liftedObj`, `commMatrix`, `constraintMatrix`, `lifted_problem_equiv_initial` |
| Sections 4–6 (Scaling balance & Chebyshev filters) | `Papers/arxiv_2207_04555/ChebyshevPrecond.lean` | `gamma_balance_lower_bound`, `gamma_balance_attained`, `chebyshevFilterPoly`, `chebyshevFilterPoly_cond_le_three` |
| Section 4 (Primal Approach, Algorithm 1) | `Papers/arxiv_2207_04555/PrimalApproach.lean` | `PrimalDualVec`, `primalBlockOp`, `primalBlockAdj`, `primalBlockGram_symmMaxEig_eq`, `primalBlockGram_symmMinPosEig_eq`, `primalBlockGram_cond_min_at_gammaStar`, `decentralizedAPDGSeq`, `decentralizedAPDG_complexity`, `primal_obj_gap_quadratic_counterexample`, `chebyshevAPDG_complexity`, `chebyshevBlockGram`, `decentralizedAPDGAdjointSeq`, `decentralizedAPDGAdjointSeq_eq`, `chebyshevAPDGAdjoint_complexity` |
| Section 5 (Globally Dual Approach, Algorithm 2) | `Papers/arxiv_2207_04555/GloballyDualApproach.lean` | `globallyDualObj`, `globallyDualGrad`, `globallyDual_hasLipschitzGrad`, `globallyDual_strongConvexOn_range`, `globallyDual_primal_recovery_of_grad_le`, `globallyDual_primal_recovery_counterexample`, `globallyDualAdjointSeq`, `globallyDual_complexity`, `chebyshevGloballyDual_complexity` |
| Section 6 (Locally Dual Approach) | `Papers/arxiv_2207_04555/LocallyDualApproach.lean` | `nullDim`, `nullSpaceBasisCLM`, `liftedNullSpaceCLM`, `reducedLocalObj`, `reduced_cond_le`, `locallyDual_constrainedConj_eq`, `locallyDual_complexity`, `chebyshevLocallyDual_complexity` |
| Section 7 (Numerical Experiments & Witness) | `Papers/arxiv_2207_04555/QuadraticNetworkInstance.lean` | `quadLocalObj`, `quadLocalGrad`, `quadLocalObj_strongConvexOn`, `quadLocalObj_hasLipschitzGrad`, `pathGraphThree_connected`, `decentralized_affinely_constrained_joint_witness` |
| Formalization notes & counterexamples | `## Formalization Notes` | Lemma 1 PSD/nonzero fixes, Section 4 objective-gap and adjoint Chebyshev APDG notes, and Section 5 primal-recovery threshold notes |
