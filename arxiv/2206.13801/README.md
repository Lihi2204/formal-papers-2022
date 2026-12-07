# Joint Precoding for Active Intelligent Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled preprint `2022June11Arxiv.tex` (`arXiv:2206.13801v1`).

### 1. Omitted Penetration Efficiency Factor $\kappa$ in Optimal MMSE Receiver and Covariance

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section III.A, eq. (13) (line 317) and the display for $\mathbf{E}_k^\star$ (eq. (15), line 325).
- **Note**: In Section II.B (line 243) and Section III.A (line 295), the desired-signal matrix for user $k$ carries the active-ITS penetration efficiency factor $\kappa$, i.e., $\mathbf{S}_k = \kappa \mathbf{H}_k^{\operatorname{H}} \boldsymbol{\Phi} \mathbf{G} \mathbf{W}_k$. However, eq. (13) writes $\mathbf{U}_k^\star = \bar{\mathbf{V}}_k^{-1} \mathbf{H}_k^{\operatorname{H}} \boldsymbol{\Phi} \mathbf{G} \mathbf{W}_k$ without $\kappa$, and eq. (15) writes $\mathbf{E}_k^\star = \mathbf{I}_s - \mathbf{W}_k^{\operatorname{H}} \mathbf{G}^{\operatorname{H}} \boldsymbol{\Phi}^{\operatorname{H}} \mathbf{H}_k \bar{\mathbf{V}}_k^{-1} \mathbf{H}_k^{\operatorname{H}} \boldsymbol{\Phi} \mathbf{G} \mathbf{W}_k$ without $\kappa^2$. Whenever $\kappa \notin \{0, 1\}$, this unscaled receiver is not the MMSE stationary point and fails to achieve equality between the WMMSE objective and the achievable rate $\log|\mathbf{I} + \boldsymbol{\Gamma}_k|$.
- **Counterexample and formalization**: Formalized in `Papers/arxiv_2206_13801/WMMSEEquivalence.lean`:
  - `erratum_unscaled_mmseReceiver_suboptimal` constructs an explicit active-ITS instance ($M_t = M_r = N = K = s = 1$, $\kappa = 1/2$, $\delta = 1$, $\sigma_0^2 = 1$, $\mathbf{G} = \mathbf{H}_0 = \boldsymbol{\Phi} = \mathbf{W}_0 = 1$) where the unscaled receiver yields strictly larger MSE trace ($1 > 5/6$) and strictly smaller WMMSE objective ($\log 3 - 2 < \log(6/5)$).
  - `optMmseReceiver` and `optMmseMatrix` restore $\kappa$ and $\kappa^2$, proving global MMSE optimality (`optMmseReceiver_loewner_min`, `optMmseReceiver_minimizes_trace`) and exact WMMSE--WSR equality (`wmmse_equivalence`).

### 2. Omitted Modulus Factor $|e_n|$ in Element-Wise Optimal Amplification Factor

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section III.C, line 603 and eq. (42) (lines 605–607).
- **Note**: In subproblem $\mathcal{P}_{4\text{-}2}$ (eq. (38a), line 579), the linear term in $a_n$ is $2\operatorname{Re}\{a_n \theta_n^* e_n\} = 2 a_n |e_n| \cos(-\varphi_n + \angle e_n)$. At the optimal phase $\varphi_n = \angle e_n - \pi$ (eq. (41)), $\cos(-\varphi_n + \angle e_n) = -1$, so $2\operatorname{Re}\{a_n \theta_n^* e_n\}$ reduces to $-2 a_n |e_n|$. Line 603 omits the factor $|e_n|$ and writes $-2 a_n$, resulting in eq. (42) having numerator $1$ instead of $|e_n|$ (and in particular giving a strictly positive $a_n > 0$ even when $e_n = 0$).
- **Counterexample and formalization**: Formalized in `Papers/arxiv_2206_13801/TransmissiveOptimization.lean`:
  - `erratum_unit_numerator_amp_suboptimal` constructs a concrete instance ($N = 1$, $\kappa = 1$, $\delta = 1$, $\eta = 0$, $\Omega_{0,0} = 1$, $D_{0,0} = 1$, $T_{0,0} = 1$, $c_0 = -2$, so $|e_0| = 2 \ne 1$) where the paper's formula $a_0^{\text{paper}} = 1/2$ yields surrogate objective $-1.5$, strictly worse than the true minimum $-2.0$ attained at $a_0^\star = |e_0|/2 = 1$.
  - `optElementAmp` and `optElementAmpConstrained` restore $|e_n|$ in the numerator, proved globally optimal in `optElementAmp_minimizes_surrogate` and `optElementAmpConstrained_minimizes_surrogate_ge_one`.

### 3. Matrix Transpose Typo $\mathbf{G}$ vs. $\mathbf{G}^{\operatorname{H}}$ in Linear Trace Terms

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section III.C, lines 460, 474, and 478.
- **Note**: For $\mathbf{W}_k \in \mathbb{C}^{M_t \times s}$, $\mathbf{G} \in \mathbb{C}^{N \times M_t}$, $\boldsymbol{\Phi} \in \mathbb{C}^{N \times N}$, $\mathbf{H}_k \in \mathbb{C}^{N \times M_r}$, $\mathbf{U}_k \in \mathbb{C}^{M_r \times s}$, and $\mathbf{F}_k \in \mathbb{C}^{s \times s}$, the conjugate linear trace term from eq. (17a) (line 351) is $\operatorname{Tr}(\alpha_k \kappa \mathbf{F}_k \mathbf{W}_k^{\operatorname{H}} \mathbf{G}^{\operatorname{H}} \boldsymbol{\Phi}^{\operatorname{H}} \mathbf{H}_k \mathbf{U}_k)$. Lines 460, 474, and 478 write $\mathbf{G}$ instead of $\mathbf{G}^{\operatorname{H}}$ in $\mathbf{W}_k^{\operatorname{H}} \mathbf{G} \boldsymbol{\Phi}^{\operatorname{H}} \mathbf{H}_k \mathbf{U}_k$ and $\mathbf{C}_k = \alpha_k \kappa \mathbf{H}_k \mathbf{U}_k \mathbf{F}_k \mathbf{W}_k^{\operatorname{H}} \mathbf{G}$, which is conformable only when $M_t = N$.
- **Formalization**: `itsLinearCoeffMatrix` in `Papers/arxiv_2206_13801/TransmissiveOptimization.lean` uses $\mathbf{G}^{\operatorname{H}}$ ($\mathbf{C}_k = \alpha_k \kappa \mathbf{H}_k \mathbf{U}_k \mathbf{F}_k \mathbf{W}_k^{\operatorname{H}} \mathbf{G}^{\operatorname{H}} \in \mathbb{C}^{N \times N}$), matching general antenna dimensions $M_t, N$ and satisfying `sum_trace_linear_eq_re_trace_C`.

### 4. Sign of Linear Remainder Term in $\chi_n$

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section III.C, eq. (37) (line 570).
- **Note**: In the coordinate decomposition $h(\mathbf{a}, \boldsymbol{\theta}) = f_n(a_n, \theta_n) + \chi_n$, the linear term in $f(\mathbf{a}, \boldsymbol{\theta})$ (eq. (32a)) is $-2\operatorname{Re}\{\sum_{i=1}^N a_i \theta_i^* c_i\}$. Eq. (37) writes $+2\operatorname{Re}\{\sum_{i \ne n} a_i \theta_i^* c_i\}$ in $\chi_n$ instead of $-2\operatorname{Re}\{\sum_{i \ne n} a_i \theta_i^* c_i\}$.
- **Formalization**: `itsElementConstTerm` in `Papers/arxiv_2206_13801/TransmissiveOptimization.lean` uses the `-` sign, yielding the exact decomposition `itsPenalizedObj_eq_elementSurrogate_add_const`.

### 5. Cross-Block Hermitian Symmetry $\boldsymbol{\Omega}_{r,i} = \boldsymbol{\Omega}_{i,r}^{\operatorname{H}}$

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section IV, lines 715 and 737.
- **Note**: When the block sizes $\hat{N}_i$ and $\hat{N}_r$ differ, the off-diagonal block $\boldsymbol{\Omega}_{i,r} \in \mathbb{C}^{\hat{N}_i \times \hat{N}_r}$ is rectangular, so Hermitian symmetry of $\boldsymbol{\Omega}$ gives $\boldsymbol{\Omega}_{r,i} = \boldsymbol{\Omega}_{i,r}^{\operatorname{H}}$ rather than $\boldsymbol{\Omega}_{i,r} = \boldsymbol{\Omega}_{i,r}^{\operatorname{H}}$.
- **Formalization**: `blockQuadForm_hermitian_symm` in `Papers/arxiv_2206_13801/BlockAmplifying.lean` uses exact Hermitian symmetry $\Omega_{n',n} = \overline{\Omega_{n,n'}}$.

### 6. Summation Index and Sign in Block Remainder $\chi_r$

- **Location**: `2022June11Arxiv.tex` (`arXiv:2206.13801v1`), Section IV, eq. (53) (line 842).
- **Note**: In the block-partitioned subproblem $\mathcal{P}_5$ (eqs. (51a)–(51b)), the remainder $\chi_r$ in eq. (53) writes the inner sum over $j = 1, \dots, R$ without excluding $j = r$ (which would double-count cross-terms already in $2\operatorname{Re}\{a_r z_r\}$), and writes $+2\operatorname{Re}\{\sum_{i \ne r} a_i \boldsymbol{\theta}_i^{\operatorname{H}} \mathbf{c}_i\}$ instead of $-2\operatorname{Re}\{\sum_{i \ne r} a_i \boldsymbol{\theta}_i^{\operatorname{H}} \mathbf{c}_i\}$ from eq. (32a).
- **Formalization**: `blockConstTerm` in `Papers/arxiv_2206_13801/BlockAmplifying.lean` excludes $j = r$ and uses the `-` sign, yielding the exact identity `blockObj_eq_quad_subproblem`.

## Source & Attribution

- **Title**: *Joint Precoding for Active Intelligent Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks*
- **Author(s)**: Xie Xie, Chen He, Feifei Gao, Zhu Han, Z. Jane Wang
- **Copyright**: Copyright © 2022 Xie Xie, Chen He, Feifei Gao, Zhu Han, Z. Jane Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13801 (`arXiv:2206.13801v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical models, problem reformulations, duality theorems, closed-form coordinate updates, convergence proofs, complexity formulas, and block-amplifying reductions in `arXiv:2206.13801v1` (Sections II–IV), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All declarations are isolated inside `namespace Papers.arxiv_2206_13801`.

Section I is introductory prose, Section V reports Monte Carlo numerical simulation plots without analytical theorem statements, and Section VI is the concluding summary. Six minor algebraic and typographical discrepancies in the compiled preprint (`arXiv:2206.13801v1`) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II.A | UPA steering vectors (eq. (2)) and Saleh--Valenzuela multipath mmWave channels $\mathbf{G}, \mathbf{H}_k$ | `Papers/arxiv_2206_13801/ChannelAndSystem.lean` | `upaArrayResponse`, `upaArrayResponseVec_normSq_eq_one`, `salehValenzuelaChannel`, `bsToItsChannel`, `itsToUeChannel` |
| Section II.B | Active-ITS diagonal amplification/phase matrices $\mathbf{A}, \boldsymbol{\Theta}, \boldsymbol{\Phi} = \mathbf{A} \circ \boldsymbol{\Theta}$, received signals, covariance $\mathbf{V}_k$, SINR $\boldsymbol{\Gamma}_k$, and achievable rates $\mathcal{R}_k$ | `Papers/arxiv_2206_13801/ChannelAndSystem.lean` | `ampDiagMatrix`, `phaseDiagMatrix`, `transmissiveCoeffMatrix`, `ueReceivedSignal_eq_endToEnd`, `interferenceNoiseCov_posDef`, `sinrMatrix`, `achievableRate_nonneg` |
| Section II.C | WSR maximization $\mathcal{P}_1$ (eqs. (9a)–(9d)), passive-RIS reduction (Remark 1), and finite WSR upper bound | `Papers/arxiv_2206_13801/ChannelAndSystem.lean` | `weightedSumRate`, `bsPowerUsed`, `itsPowerUsed`, `passiveRIS_specialization`, `weightedSumRate_le_upperBound` |
| Section III.A | Stochastic MMSE derivation, WMMSE reformulation $\mathcal{P}_2$ (eqs. (12a)–(12b)), closed-form $\mathbf{U}_k^\star, \mathbf{F}_k^\star$ (eqs. (13)–(14)), Woodbury identity, and global WMMSE--WSR equivalence | `Papers/arxiv_2206_13801/WMMSEEquivalence.lean` | `mmseMatrix_eq_expectation`, `optMmseReceiver`, `optMmseMatrix_eq_inv_one_add`, `optAuxWeight`, `wmmse_equivalence`, `erratum_unscaled_mmseReceiver_suboptimal` |
| Section III.B | BS linear precoding subproblem $\mathcal{P}_{3\text{-}1}$, dual problem $\mathcal{P}_{3\text{-}2}$, Lemma 1 weak and strong duality under Slater's condition, KKT precoder $\mathbf{W}_k(\varepsilon)$, bisection monotonicity, and subgradients (Algorithms 1–2) | `Papers/arxiv_2206_13801/PrecodingOptimization.lean` | `precodingQuadMatrix_posSemidef`, `precodingSubproblemObj_convex`, `precoding_weak_duality`, `precoding_strong_duality`, `optPrecoder_optimal_for_combined`, `combinedResidual_antitone_in_eps`, `precodingLagrangianDualFn_supergradient` |
| Section III.C | Trace condensation, Hadamard-diagonal vectorization ($\boldsymbol{\Omega} = \mathbf{D} \circ \mathbf{T}^{\operatorname{T}}$), Schur product PSD, coordinate ASO phase/amplitude updates (eqs. (41)–(42), Algorithm 3) | `Papers/arxiv_2206_13801/TransmissiveOptimization.lean` | `itsHadamardKernel_posSemidef`, `sum_mmse_trace_transmissive_eq_itsVectorObj_add_const`, `optElementPhase_minimizes_phaseTerm`, `optElementAmp_minimizes_surrogate`, `asoElementUpdate_monotone`, `erratum_unit_numerator_amp_suboptimal` |
| Section III.D | BCD-based joint precoding algorithm (Algorithm 4), monotonic WSR ascent, convergence to a finite limit, and arithmetic complexity | `Papers/arxiv_2206_13801/TransmissiveOptimization.lean` | `bcdJointPrecodingStep_monotone_wsr`, `bcdJointPrecodingSeq_monotone`, `bcdJointPrecodingSeq_converges`, `bcdIterationComplexity` |
| Section IV | Block-amplifying active-ITS circuit power savings, block partition quadratic reduction $\mathcal{P}_5$ (eqs. (51a)–(51b)), optimal block amplification factor, $R = N$ specialization (Remark 2), and intended-domain non-vacuity witness | `Papers/arxiv_2206_13801/BlockAmplifying.lean` | `blockAmpCircuitPower_le_elementAmpCircuitPower`, `blockObj_eq_quad_subproblem`, `optBlockAmp_global_min`, `optBlockAmpConstrained_global_min`, `blockSubproblem_elementWise_specialization`, `intendedDomain_joint_nonvacuity` |
