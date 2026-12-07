# Port-Hamiltonian Dynamic Mode Decomposition (`arXiv:2204.13474v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Riccardo Morandin, Jonas Nicodemus, and Benjamin Unger,
> *Port-Hamiltonian Dynamic Mode Decomposition*, `arXiv:2204.13474v2`
> (also published in *SIAM Journal on Scientific Computing*, 2023, DOI `10.1137/22M149329X`;
> compiled LaTeX source in `MorNU22.tex`).

## Source & Attribution

- **Title**: *Port-Hamiltonian Dynamic Mode Decomposition*
- **Author(s)**: Riccardo Morandin, Jonas Nicodemus, Benjamin Unger
- **Copyright**: Copyright © 2022 Riccardo Morandin, Jonas Nicodemus, Benjamin Unger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13474 (`arXiv:2204.13474v2`, DOI: https://doi.org/10.1137/22M149329X)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

- **Shared `PaperLib` Foundations (`PaperLib.Analysis.Matrix.SkewProcrustes`)**:
  - Rectangular Frobenius least-squares Pythagorean splitting, minimum-norm Moore–Penrose
    optimality of `Z₁ * Z₀.pinv`, sharp uniqueness criterion
    `IsEmpty m ∨ Z₀.rank = Fintype.card n`, and full-row-rank left-pseudoinverse Frobenius bound.
  - General-matrix positive-semidefinite cone projection `Matrix.posSemidefProj` via `Matrix.symPart`
    and `Matrix.IsHermitian.posSemidefPart`, orthogonal conjugation equivariance, spectral squared
    Frobenius norm formulas, and Gillis–Sharma unique `(Skew, PosSemidef)` Frobenius splitting.
  - Deng–Hu–Zhang skew-symmetric Procrustes theory over `Matrix.IsBlockSVD`
    (`Matrix.IsSkewProcrustesMin`, `Matrix.skewProcrustesMultiplier`, `Matrix.skewProcrustesSol`),
    complete affine-block minimizer characterization, unique minimum-norm solution at `J₄ = 0`,
    universal existence, and sharp uniqueness threshold `Fintype.card n ≤ T.rank + 1`.
- **Paper Modules (`Papers/arxiv_2204_13474/` + `Papers/arxiv_2204_13474.lean`, in `namespace Papers.arxiv_2204_13474`)**:
  - `PortHamiltonianSystem.lean`: Section 1 weighted Frobenius seminorm bridges
    (`weightedFrobNorm_eq_sqrt_trace`, `weightedFrobNorm_mul_transpose_self`) and quadratic
    Hamiltonian `quadHamiltonian`; Section 2.2 continuous-time descriptor and co-energy
    port-Hamiltonian realizations (`IsDescriptorLtiPH`, `IsCoEnergyPHStructure`), invertibility
    of `E` and `Q`, partitioned block equivalence, congruence invariance, bridge to
    `Dynamics.IsLinearPortHamiltonian`, instantaneous and integral Willems dissipation
    inequalities, unforced Lyapunov monotonicity, power-conserving and dissipative
    interconnections, and converse port-Hamiltonian realization for a prescribed quadratic
    Hamiltonian.
  - `DiscretePortHamiltonian.lean`: Section 2.2 implicit-midpoint discrete-time port-Hamiltonian
    systems (`SatisfiesDiscretePHStep`, `SatisfiesDiscretePH`, `SatisfiesVarStepDiscretePH`),
    unconditional pencil invertibility for all `δt > 0` (`isUnit_midpoint_pencil`), explicit
    state-output recursion equivalence, single-step and variable-step discrete passivity, and
    unforced Lyapunov monotonicity; Section 4.1 & 4.3 $n = 6$ SISO and MIMO Mass-Spring-Damper
    realizations (`msdHamiltonianMat`, `msdSkewMat`, `msdDissipationMat`, `msdInputMat`,
    `msdMIMOInputMat`, `isCoEnergyPHStructure_msd`, `isCoEnergyPHStructure_msd_benchmark`).
  - `ProblemFormulation.lean`: Section 2.1 stacked DMD and Operator Inference snapshot matrices,
    Euclidean $\ell_2$ sum-of-squares to Frobenius norm equivalence, `Z₁ * Z₀.pinv` optimality and
    uniqueness, repaired skinny-SVD pseudoinverse with `Fin 2` counterexample, finite-difference
    derivative convergence, and reduced OI POD projection; Section 3.1 midpoint snapshot
    matrices, reduced and full-order `IsPHDMDMin`, discrete-pH consistency, congruence invariance
    and continuous-time realization extraction, convexity, unconditional solvability for
    arbitrary-rank `T`, lossless and dissipative-Hamiltonian specializations, and joint-`H`
    zero-infimum and attainment analysis.
  - `IterativeProcrustes.lean`: Section 3.2 skew-symmetric Procrustes reduction, repaired
    Theorem 3.4 with compiling `Fin 2` counterexamples to literal `(3.4)` and
    full-rank uniqueness, PSD Procrustes convexity, full-row-rank solvability/uniqueness, rank-1
    Gillis–Sharma zero-infimum non-attainment, repaired gradient calculus and spectral smoothness
    (`alg1LipschitzConst`, `alg1CondRatio`) with `Fin 2` counterexample to line 504, Nesterov FGM
    momentum recurrence, projected-gradient descent, Algorithm 1 structure preservation, and
    safety-reinitialized monotonic descent.
  - `ProjectedSolution.lean`: Section 3.3 weighted pHDMD problem `IsWeightedPHDMDMin`, diagonal
    and midpoint power-balance identities, skinny-SVD closed-form minimum-norm solution
    (Theorem 3.7), basis-free `existsUnique_minNorm_isWeightedPHDMDMin`, Remark 3.8
    vanishing corollaries, and academic $2 \times 2$ toy example; Section 3.4 full-row-rank
    Lemma 3.11 bound and rank-deficient sharpness counterexample, `(2, 1)`-block unweighted
    reformulation and modification `(3.14)`, Example 3.12 repaired residual norm
    `√(41 / 20) < √(5 / 2)` refuting `√(200 / 105)`; and Section 4.0 relative stopping criterion,
    relative cost functionals, and continuous-time LTI $\mathcal{H}_2$ and $\mathcal{H}_\infty$
    transfer-function norms.

## Source-to-Lean Correspondence

| Source section / label | Lean module | Key declarations (`Papers.arxiv_2204_13474.*`) |
| :--- | :--- | :--- |
| Sec. 1 (`eqn:LTI`, `eqn:Hamiltonian`, `eqn:dissipationInequality`, `eqn:weightedFrobeniusNorm`) | `PortHamiltonianSystem.lean` | `weightedFrobNorm_mul_transpose_self`, `quadHamiltonian`, `SatisfiesLTISystem`, `quadHamiltonian_add_le_of_coEnergyPH_interconnect` |
| Sec. 2.1 (`subsec:DMD`, `eqn:DMDminimization`, `eqn:DMDminimizationMatrix`, `rem:derivativeApprox`) | `ProblemFormulation.lean` | `dmd_sum_euclidean_norm_sq_eq_frobenius_norm_sq`, `dmdMinNormSol_unique_iff_rank_eq_add_card`, `pinv_skinny_svd_eq`, `tendsto_finiteDiffState_of_hasDerivAt` |
| Sec. 2.2 (`def:ltiPH`, `eqn:pHsystem`, `eq:pHSystem`, `eq:pHSystem2`) | `PortHamiltonianSystem.lean` | `IsDescriptorLtiPH`, `isDescriptorLtiPH_iff_exists_blocks`, `IsCoEnergyPHStructure`, `descriptor_block_eq_iff_coEnergy_eq`, `coEnergyPH_dissipation_ineq`, `exists_isCoEnergyPHStructure_of_dissipation_ineq` |
| Sec. 2.2 (`eq:discretePH`, `eq:discreteExplicitPH`, `eq:discretePH2`, `eq:discretePassivity`) | `DiscretePortHamiltonian.lean` | `SatisfiesDiscretePHStep`, `isUnit_midpoint_pencil`, `satisfiesDiscretePH_iff_explicit_recursion`, `discretePH_dissipation_ineq`, `quadHamiltonian_le_of_discretePH_unforced` |
| Sec. 3.1 (`problem:pHDMD`, `eqn:pHDMDminimzation`, `eqn:dissipativeHamiltonianDMD`) | `ProblemFormulation.lean` | `IsPHDMDFeasible`, `IsPHDMDMin`, `exists_isPHDMDMin`, `IsDissHamiltonianDMDMin`, `isGLB_jointHamiltonianDMD_zero`, `attained_jointHamiltonianDMD_iff` |
| Sec. 3.2 (`eq:skewSymProcrustes`, `thm:skewSymmetricProcrustes`, `eq:spsdProcrustes`, `alg:pHDMDIteration`) | `IterativeProcrustes.lean` | `skewSymmetricProcrustes_solution_and_uniqueness`, `IsPosSemidefProcrustesMin`, `psdProcrustesGrad`, `alg1LipschitzConst`, `alg1CondRatio`, `fgmAlphaSeq`, `phDMDFGMIter`, `phDMDFGMStep_safety_reinit_norm_le` |
| Sec. 3.3 (`problem:projPHDMD`, `thm:projectedApproach`, `ex:toyExample:projected`, `lem:skewAndSpsdFit`) | `ProjectedSolution.lean` | `IsWeightedPHDMDMin`, `weightedPHDMD_diag_midpoint_power_balance`, `isWeightedPHDMDMin_projPHDMDSol`, `projPHDMD_optimal_norm_sq_eigenvalues₀`, `existsUnique_minNorm_isWeightedPHDMDMin`, `isWeightedPHDMDMin_toy_iff` |
| Sec. 3.4 (`lem:correlation`, `eqn:phDMD:reformulation`, `eqn:pHDMDoptimzation:21component`, `ex:toyExample:projected:counterexample`) | `ProjectedSolution.lean` | `exists_pos_frobenius_norm_sub_le_weighted`, `projPHDMDSkewMod`, `projPHDMDSkewMod_unweighted_norm_sq_improvement`, `toy_unweighted_norm_iter1_eq`, `toy_unweighted_norm_iter1_ne_erratum` |
| Sec. 4 (`sec:numerics`, `sec:msd`) | `ProjectedSolution.lean`, `DiscretePortHamiltonian.lean` | `phDMDRelStepChange`, `phDMDRelCost`, `phDMDWeightedRelCost`, `ltiTransferFunc`, `transferFuncH2Norm`, `transferFuncHInfNorm`, `isCoEnergyPHStructure_msd`, `isCoEnergyPHStructure_msd_benchmark` |

## Formalization Notes

Six minor statement discrepancies in `MorNU22.tex`
(`arXiv:2204.13474v2`) are documented below with compiling `Fin 2` counterexamples under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp repaired theorems:

1. **Skinny-SVD Moore–Penrose pseudoinverse transpose (`MorNU22.tex:226`, `arXiv:2204.13474v2`,
   Section 2.1)**: For skinny SVD $Z_0 = V \Sigma W^\top$ with $V \in \mathrm{St}(n+m, r)$,
   $\Sigma \in \mathrm{GL}_r(\mathbb{R})$, $W \in \mathrm{St}(M, r)$, the manuscript writes
   $Z_0^\dagger = W \Sigma^{-1} V$ without the transpose on $V^\top$. Even for square
   $r = n + m = M = 2$, the $90^\circ$ rotation $V \in \mathrm{St}(2, 2)$ with $\Sigma = W = I_2$
   gives $Z_0^\dagger = V^\top = -V \neq V$
   (`Papers.arxiv_2204_13474.not_pinv_skinny_svd_untransposed_fin_two` in
   `ProblemFormulation.lean`). The sharp formula $(V \Sigma W^\top)^\dagger = W \Sigma^{-1} V^\top$
   is proved in `Papers.arxiv_2204_13474.pinv_skinny_svd_eq`.
2. **Joint positive-definite Hamiltonian optimization (`MorNU22.tex:423-431`, `arXiv:2204.13474v2`,
   Section 3.1, Remark 3.3)**: Optimizing jointly over $\widehat{H} \succ 0$, $\widetilde{J}^\top =
   -\widetilde{J}$, $\widetilde{R} \succeq 0$ always has infimum $0$
   (`Papers.arxiv_2204_13474.isGLB_jointHamiltonianDMD_zero`), but contrary to the remark's
   unqualified non-solvability claim, the infimum $0$ is attained whenever the data admit an exact
   dissipative Hamiltonian relation—both at $\dot{\hat{X}} = 0$
   (`Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_zero_deriv_fin_two`) and for full-rank
   nonzero data $\dot{\hat{X}} = -I_2, \hat{X} = I_2$
   (`Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_nonzero_data_fin_two`). Exact
   attainment and strict non-attainment are characterized in
   `Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_iff`,
   `Papers.arxiv_2204_13474.not_attained_jointHamiltonianDMD_of_pos_smul`, and
   `Papers.arxiv_2204_13474.not_attained_jointHamiltonianDMD_of_zero_state`
   (`ProblemFormulation.lean`).
3. **Skew-symmetric Procrustes orthogonal conjugation (`MorNU22.tex:456-474`, `arXiv:2204.13474v2`,
   Section 3.2, Theorem 3.4 `(3.4)`)**: For SVD $\mathcal{T} = V \Sigma W^\top$, formula `(3.4)`
   conjugates by $V^\top [\cdots] V$ with blocks of $V \mathcal{Z}_1 W^\top$ rather than
   $V [\cdots] V^\top$ with blocks of $V^\top \mathcal{Z}_1 W$. This fails on full-rank `Fin 2`
   data (`Papers.arxiv_2204_13474.not_isSkewProcrustesMin_literal_eq_3_4_fin_two` in
   `IterativeProcrustes.lean`); the repaired characterization is proved in
   `Papers.arxiv_2204_13474.skewSymmetricProcrustes_solution_and_uniqueness` (via
   `Matrix.IsBlockSVD.isSkewProcrustesMin_iff`).
4. **Skew-symmetric Procrustes uniqueness rank threshold (`MorNU22.tex:475`, `arXiv:2204.13474v2`,
   Section 3.2, Theorem 3.4)**: The theorem states uniqueness iff $\mathrm{rank}(T) = \tilde{n}$,
   whereas a $1 \times 1$ real skew-symmetric block $\widetilde{\mathcal{J}}_4$ is necessarily zero,
   so corank $1$ ($\mathrm{rank}(T) = \tilde{n} - 1$) still yields a unique minimizer. This is
   demonstrated on `Fin 2` with $\mathrm{rank}(T) = 1$ in
   `Papers.arxiv_2204_13474.not_unique_iff_rank_eq_card_fin_two`; the sharp criterion
   `Fintype.card n ≤ T.rank + 1` is proved in
   `Papers.arxiv_2204_13474.skewSymmetricProcrustes_solution_and_uniqueness`
   (`IterativeProcrustes.lean`).
5. **Algorithm 1 gradient transpose (`MorNU22.tex:504`, `arXiv:2204.13474v2`, Section 3.2,
   Algorithm 1 line 4)**: Line 4 writes $\nabla = Q \mathcal{T} \mathcal{T}^\top -
   \mathcal{Z}_2 \mathcal{T}$ without the transpose on $\mathcal{T}^\top$ in the second term
   (ill-typed for $\tilde{M} \neq \tilde{n}$ and non-descent on square $2 \times 2$ nilpotent data
   $T = Z_2 = E_{0, 1}$, refuted in
   `Papers.arxiv_2204_13474.alg1_line504_literal_grad_counterexample_fin_two`). The exact gradient
   $Q \mathcal{T} \mathcal{T}^\top - \mathcal{Z}_2 \mathcal{T}^\top$ and proximal descent are
   proved in `Papers.arxiv_2204_13474.psdProcrustesHalfSq_eq_taylor` and
   `Papers.arxiv_2204_13474.psdProcrustesHalfSq_psdProjGradStep_add_le`
   (`IterativeProcrustes.lean`).
6. **Example 3.12 arithmetic residual norm (`MorNU22.tex:798`, `arXiv:2204.13474v2`, Section 3.4,
   Example 3.12)**: For $\widetilde{\mathcal{J}}^{(1)} = \begin{bmatrix} 0 & -1/5 \\ 1/5 & 0
   \end{bmatrix}$, the residual $\mathcal{Z} - (\widetilde{\mathcal{J}}^{(1)} -
   \widetilde{\mathcal{R}}^\star)\mathcal{T} = \begin{bmatrix} 1 & 2/5 \\ 4/5 & 1/2 \end{bmatrix}$
   has squared Frobenius norm $41/20 \neq 200/105$
   (`Papers.arxiv_2204_13474.toy_unweighted_norm_iter1_ne_erratum`), while preserving the
   qualitative strict improvement $\sqrt{41/20} < \sqrt{5/2}$
   (`Papers.arxiv_2204_13474.toy_unweighted_norm_iter1_eq`,
   `Papers.arxiv_2204_13474.toy_unweighted_norm_iter1_lt_star` in `ProjectedSolution.lean`).

## Verification & Scope Notes

- Verified `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical simulation trajectories and solver runtime plots in Section 4 (`figures/*.pgf` and
  `tables/msd_n_6_m_1_table.tex`) report MATLAB numerical experiment outputs rather than formal
  theorems; all mathematical definitions, system realizations (Figure 1), relative error
  functionals, and $\mathcal{H}_2$ / $\mathcal{H}_\infty$ system norms in Section 4 are
  formalized.
