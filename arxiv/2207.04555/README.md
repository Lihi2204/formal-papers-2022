# Decentralized Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches (`arXiv:2207.04555`)

Lean 4 formalization of the mathematical definitions, spectral lemmas, primal-dual and dual algorithms, Chebyshev polynomial preconditioning bounds, and linear convergence rate guarantees from Rogozin, Yarmoshik, Kopylova, and Gasnikov (`arXiv:2207.04555`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Lemma 1 (, `main.tex`, lines 90–96)

#### Note

Lemma 1 of `arXiv:2207.04555` (`main.tex`, Section 2, lines 90–96) states that for any two matrices $P$ and $Q$ satisfying $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$,

$$\sigma_{\max}(P \otimes I + I \otimes Q) = \sigma_{\max}(P) + \sigma_{\max}(Q), \qquad \sigma_{\min}^+(P \otimes I + I \otimes Q) = \min\{\sigma_{\min}^+(P), \sigma_{\min}^+(Q)\}.$$

Without requiring $P$ and $Q$ to be symmetric positive semidefinite (in particular, in line 98 of the proof the singular value decompositions $P = U_P \Sigma_P V_P^\top$ and $Q = U_Q \Sigma_Q V_Q^\top$ require $U_P = V_P$ and $U_Q = V_Q$ so that $(U_P^\top \otimes U_Q^\top)(P \otimes I + I \otimes Q)(V_P \otimes V_Q) = \Sigma_P \otimes I + I \otimes \Sigma_Q$), the identities do not hold for general matrices with zero minimal singular value:

1. **Non-symmetric matrices**: Taking
   $$P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix},$$
   both matrices satisfy $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$, $\sigma_{\max}(P) = \sigma_{\max}(Q) = 1$, and $\sigma_{\min}^+(P) = \sigma_{\min}^+(Q) = 1$, whereas
   $$\sigma_{\max}(P \otimes I_2 + I_2 \otimes Q) \le \sqrt{3} < 2 = \sigma_{\max}(P) + \sigma_{\max}(Q).$$
2. **Symmetric indefinite matrices**: Taking
   $$P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix},$$
   both matrices are symmetric with $\sigma_{\min}(P) = \sigma_{\min}(Q) = 0$ and $\sigma_{\max}(P) = \sigma_{\max}(Q) = 1$, whereas
   $$\sigma_{\max}(P \otimes I_2 + I_2 \otimes Q) = 1 \ne 2 = \sigma_{\max}(P) + \sigma_{\max}(Q).$$

In Sections 4–6 of the paper, Lemma 1 is applied exclusively to symmetric positive semidefinite Gram matrices $B^\top B$ and $W^2$ (both having nontrivial kernels), where the symmetric PSD hypothesis holds.

#### Formalized Counterexamples and Amended Statements

- Counterexamples in `Papers/arxiv_2207_04555/SpectralKronecker.lean`:
  - `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_nonsymm`
  - `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_indef`
- Amended theorems (for nonzero symmetric positive semidefinite matrices $P, Q$ with nontrivial kernels) in `Papers/arxiv_2207_04555/SpectralKronecker.lean`:
  - `Papers.arxiv_2207_04555.kronecker_sum_symmMaxEig_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_symmMinPosEig_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_singularMax_eq`
  - `Papers.arxiv_2207_04555.kronecker_sum_singularMinPos_eq`

## Source & Attribution

- **Title**: *Decentralized Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches*
- **Author(s)**: Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov
- **Copyright**: Copyright © 2022 Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04555 (`arXiv:2207.04555`); DOI: https://doi.org/10.1007/978-3-031-22990-9_7; CCIS 1739, pp. 93–105, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All declarations are isolated inside `namespace Papers.arxiv_2207_04555` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries & Kronecker Sum Spectrum)**: Formalizes maximal/minimal positive eigenvalues and singular values, Rayleigh sandwich bounds, the repaired Kronecker sum spectral identities (`kronecker_sum_symmMaxEig_eq`, `kronecker_sum_symmMinPosEig_eq`, `kronecker_sum_singularMax_eq`, `kronecker_sum_singularMinPos_eq`) for nonzero symmetric positive semidefinite matrices with nontrivial kernels, and explicit counterexamples (`kronecker_lemma_counterexample_nonsymm`, `kronecker_lemma_counterexample_indef`) documented in `## Formalization Notes`.
- **Section 3 (Problem Statement & Consensus Lifting)**: Formalizes $\mu$-strongly convex $L$-smooth local objectives (`IsSmoothStronglyConvexObj`), graph-compatible mixing matrices (`IsMixingMatrix`) including the connected graph Laplacian (`lapMatrix_isMixingMatrix`), and the exact optimality equivalence (`lifted_problem_equiv_initial`) between $\min_{Bx=0} \sum_{i=1}^m f_i(x)$ and $\min_{\mathbf{W}\mathbf{x}=0, \mathbf{B}\mathbf{x}=0} F(\mathbf{x})$.
- **Section 4 (Primal Approach — APDG & Chebyshev Acceleration)**: Formalizes the saddle-point reformulation (`primalLagrangian`, `primal_kkt_iff_isMinOn`), stacked operator $\mathbf{A} = [\mathbf{B}; \gamma\mathbf{W}]$, Gram spectrum and optimal penalty scaling $\gamma_* = \sqrt{\lambda_{\min}^+(B^\top B)} / \lambda_{\min}^+(W)$ attaining $\chi(\mathbf{A}^\top\mathbf{A}) = \chi(B^\top B) + \chi^2(W)$, linear convergence of APDG (`decentralizedAPDG_complexity`), and Chebyshev polynomial preconditioning (`chebyshevAPDG_cond_le_twelve`, `chebyshevAPDG_complexity`).
- **Section 5 (Globally Dual Approach — FGM & Algorithm 2)**: Formalizes the global Fenchel dual $\Phi(\mathbf{y}) = F^*(\mathbf{A}^\top\mathbf{y})$, $(\lambda_{\max}(\mathbf{A}^\top\mathbf{A})/\mu)$-smoothness and $(\lambda_{\min}^+(\mathbf{A}^\top\mathbf{A})/L)$-strong convexity on $\operatorname{range}(\mathbf{A})$, primal recovery bounds (`globallyDual_primal_recovery_of_grad_le`, `globallyDual_primal_recovery_of_obj_gap_le`), primal-space Algorithm 2 (`globallyDualAdjointSeq`) intertwining and complexity (`globallyDual_complexity`), and Chebyshev acceleration (`chebyshevGloballyDual_complexity`).
- **Section 6 (Locally Dual Approach — Null-Space Parametrization)**: Formalizes the orthonormal null-space basis $E$ of $\ker B$ (`nullSpaceBasisCLM`), reduced objectives $h_i(t) = f_i(Et)$ with improved conditioning $L_t / \mu_t \le L / \mu$, Hessian quadratic-form bounds, exact equivalence between the affinely constrained Fenchel conjugate $F^*_{[\mathbf{B}\mathbf{x}=0]}$ and $H^*$ (`locallyDual_constrainedConj_eq`), and Locally Dual FGM / Chebyshev-accelerated complexity (`locallyDual_complexity`, `chebyshevLocallyDual_complexity`) independent of $\chi(B^\top B)$.
- **Section 7 (Regularized Least-Squares Family & Concrete Network Witness)**: Formalizes the quadratic objective family $f_i(x) = \frac{1}{2}\|C_i x - d_i\|_2^2 + \frac{\theta}{2}\|x\|_2^2$ and instantiates a concrete 3-node connected path-graph network witness (`decentralized_affinely_constrained_joint_witness`) jointly satisfying Assumptions 1 and 2 and all hypotheses of the convergence theorems. Empirical plots and wall-clock runtime measurements from Section 7 are outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (, Lemma 1) | `Papers/arxiv_2207_04555/SpectralKronecker.lean` | `symmMaxEig`, `symmMinPosEig`, `symmPosCond`, `singularMax`, `singularMinPos`, `kronecker_sum_symmMaxEig_eq`, `kronecker_sum_symmMinPosEig_eq`, `kronecker_sum_singularMax_eq`, `kronecker_sum_singularMinPos_eq`, `kronecker_lemma_counterexample_nonsymm`, `kronecker_lemma_counterexample_indef` |
| Section 3 (, Assumptions 1–2) | `Papers/arxiv_2207_04555/ProblemFormulation.lean` | `StackedVec`, `IsSmoothStronglyConvexObj`, `IsMixingMatrix`, `lapMatrix_isMixingMatrix`, `liftedObj`, `commMatrix`, `constraintMatrix`, `lifted_problem_equiv_initial` |
| Sections 4–6 (Scaling balance & Chebyshev filters) | `Papers/arxiv_2207_04555/ChebyshevPrecond.lean` | `gamma_balance_lower_bound`, `gamma_balance_attained`, `chebyshevFilterPoly`, `chebyshevFilterPoly_cond_le_three` |
| Section 4 (, Algorithm 1) | `Papers/arxiv_2207_04555/PrimalApproach.lean` | `PrimalDualVec`, `primalBlockOp`, `primalBlockAdj`, `primalBlockGram_symmMaxEig_eq`, `primalBlockGram_symmMinPosEig_eq`, `primalBlockGram_cond_min_at_gammaStar`, `decentralizedAPDGSeq`, `decentralizedAPDG_complexity`, `chebyshevAPDG_complexity` |
| Section 5 (, Algorithm 2) | `Papers/arxiv_2207_04555/GloballyDualApproach.lean` | `globallyDualObj`, `globallyDualGrad`, `globallyDual_hasLipschitzGrad`, `globallyDual_strongConvexOn_range`, `globallyDual_primal_recovery_of_grad_le`, `globallyDualAdjointSeq`, `globallyDual_complexity`, `chebyshevGloballyDual_complexity` |
| Section 6 | `Papers/arxiv_2207_04555/LocallyDualApproach.lean` | `nullDim`, `nullSpaceBasisCLM`, `liftedNullSpaceCLM`, `reducedLocalObj`, `reduced_cond_le`, `locallyDual_constrainedConj_eq`, `locallyDual_complexity`, `chebyshevLocallyDual_complexity` |
| Section 7 ( objective family & witness) | `Papers/arxiv_2207_04555/QuadraticNetworkInstance.lean` | `quadLocalObj`, `quadLocalGrad`, `quadLocalObj_strongConvexOn`, `quadLocalObj_hasLipschitzGrad`, `pathGraphThree_connected`, `decentralized_affinely_constrained_joint_witness` |
| Root re-export | `Papers/arxiv_2207_04555.lean` | Re-exports all modules above |
| Formalization notes & counterexamples | `## Formalization Notes` | Lemma 1 symmetric PSD hypothesis analysis and counterexamples |
