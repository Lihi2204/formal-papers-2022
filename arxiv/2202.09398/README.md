# Formalization of `arXiv:2202.09398` — *Provably Private Distributed Averaging Consensus: An Information-Theoretic Approach*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

*Provably Private Distributed Averaging Consensus: An Information-Theoretic Approach*
(Mohammad Fereydounian, Aryan Mokhtari, Ramtin Pedarsani, and Hamed Hassani, `arXiv:2202.09398v1`, 2022)

Three statement discrepancies in the compiled source (`arxiv.tex` and `appendix.tex`) are recorded below, each accompanied by a compiling Lean 4 counterexample satisfying all stated hypotheses and a sharp compiling amended theorem inside `namespace Papers.arxiv_2202_09398`.

---

### 1. Misplaced Coefficient Vector in Lemma B.4

- **Compiled location**: `appendix.tex`, lines 250–256 (Lemma B.4).
- **Mathematical issue**: Lemma B.4 states that for a multivariate normal vector $(X, Y_1, \dots, Y_k)$ with $X \perp \mathbf{Y} = (Y_1, \dots, Y_k)^\top$ and invertible covariance matrix $\Sigma_{\mathbf{Y}}$,
  $$\mathcal{I}(X + a_1 Y_1, \dots, X + a_k Y_k \,;\, X) = \frac{1}{2}\log\left(1 + \sigma_X^2 \, \mathbf{a}^\top \Sigma_{\mathbf{Y}}^{-1}\mathbf{a}\right),$$
  where $\mathbf{a} = [a_1, \dots, a_k]^\top$. Line 258 of its proof, however, defines $\mathbf{Z} = \mathbf{Y} + X\mathbf{a}$ ($Z_s = a_s X + Y_s$, matching how Theorem 6.6 invokes Lemma B.4 at `appendix.tex:369–371` for $[\mathfrak{D}_i^r]_s = [\mathfrak{R}_i^r]_{sj} u_j + [\mathfrak{R}_{i,-j}^r]_{s*} \mathbf{g}_{-j}$). With the literal unscaled-signal arguments $X + a_s Y_s$, taking $k = 1$, independent $X, Y_1 \sim \mathcal{N}(0, 1)$ ($\sigma_X^2 = 1$, $\Sigma_{\mathbf{Y}} = [1] \succ 0$), and $a_1 = 2$ gives $\mathrm{Var}(X + 2 Y_1) = 5$ and $\mathcal{I}(X + 2 Y_1; X) = \frac{1}{2}\log(5/4)$, whereas the stated right-hand side evaluates to $\frac{1}{2}\log(1 + 1 \cdot 2^2 \cdot 1) = \frac{1}{2}\log 5 \neq \frac{1}{2}\log(5/4)$.
- **Lean counterexample**: `Papers.arxiv_2202_09398.not_mutualInfoRV_unrepaired_lemma_b4` in `Papers/arxiv_2202_09398/GaussianMutualInfo.lean`.
- **Amended theorems**: `Papers.arxiv_2202_09398.mutualInfoRV_add_smul_gaussian` (together with `mutualInfoRV_add_smul_gaussian_ne_top`, `toReal_mutualInfoRV_add_smul_gaussian`, `mutualInfoRV_add_smul_gaussian_pi`, `mutualInfoRV_add_smul_gaussian_pi_ne_top`, and `toReal_mutualInfoRV_add_smul_gaussian_pi`) in `Papers/arxiv_2202_09398/GaussianMutualInfo.lean`, proving
  $$\mathcal{I}(a_1 X + Y_1, \dots, a_k X + Y_k \,;\, X) = \frac{1}{2}\log\left(1 + \sigma_X^2 \, \mathbf{a}^\top \Sigma_{\mathbf{Y}}^{-1}\mathbf{a}\right).$$

---

### 2. Negative Integer Ceiling for Large $\epsilon$ in Lemma B.5

- **Compiled location**: `appendix.tex`, lines 587–596 (Lemma B.5) and line 79 (defining $\lceil a \rceil \in \mathbb{Z}$ as the smallest integer $\ge a$).
- **Mathematical issue**: Lemma B.5 states that if $\{\mathbf{x}(t)\}_{t=0}^\infty$ converges to $\mathbf{x}^*$ with $\|\mathbf{x}(t+1) - \mathbf{x}^*\|_2 \le \alpha \|\mathbf{x}(t) - \mathbf{x}^*\|_2$ for $\alpha \in (0, 1)$, then for $t_\epsilon = \min\{t \ge 0 \mid \|\mathbf{x}(t) - \mathbf{x}^*\|_2 \le \epsilon\}$ and every $\epsilon > 0$,
  $$t_\epsilon \le \left\lceil \frac{1}{\log(1/\alpha)} \cdot \log\frac{1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2}{\epsilon} \right\rceil.$$
  Adding $1$ to $\|\mathbf{x}(0) - \mathbf{x}^*\|_2$ keeps the logarithm nonnegative when $\epsilon \le 1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2$ (in particular for all $\epsilon \in (0, 1]$), but whenever $\epsilon > 1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2$ the ceiling can be strictly negative while $t_\epsilon \ge 0$. Concretely, for the non-constant geometric contraction $\mathbf{x}(t) = ((1/2)^t, 0)^\top \in \mathbb{R}^2$ converging to $\mathbf{x}^* = (0, 0)^\top$ ($\mathbf{x}(0) \neq \mathbf{x}^*$, $\|\mathbf{x}(0) - \mathbf{x}^*\|_2 = 1$) with $\alpha = 1/2 \in (0, 1)$ and $\epsilon = 8 > 0$, we have $t_8 = 0$, whereas $\left\lceil \frac{1}{\log 2}\log\frac{1 + 1}{8} \right\rceil = \lceil -2 \rceil = -2 < 0 = t_8$.
- **Lean counterexample**: `Papers.arxiv_2202_09398.not_lemma_b5_unrepaired` in `Papers/arxiv_2202_09398/ConvergenceTime.lean`.
- **Amended theorems**: `Papers.arxiv_2202_09398.seqConvTime_le_ceil_of_le_one` (proving the exact ceiling bound for all $0 < \epsilon \le 1$), `Papers.arxiv_2202_09398.seqConvTime_le_max_ceil` (proving $(t_\epsilon : \mathbb{Z}) \le \max\left(0, \left\lceil \frac{1}{\log(1/\alpha)} \log\frac{1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2}{\epsilon} \right\rceil\right)$ for all $\epsilon > 0$), and `seqConvTime_le_add_one` / `seqConvTime_le_of_pow_mul_le` in `Papers/arxiv_2202_09398/ConvergenceTime.lean`.

---

### 3. Missing Finite-Second-Moment Hypothesis in Theorem 7.2(iii)

- **Compiled location**: `arxiv.tex`, lines 259–265 (Assumption 4.1, Definition 4.2) and lines 458–468 (Theorem 7.2(iii), Eq. (26)); `appendix.tex`, lines 639–677.
- **Mathematical issue**: Assumption 4.1 (`arxiv.tex:259–262`) requires only mutually independent continuous random variables admitting Lebesgue probability density functions, without requiring finite second moments. Theorem 7.2(iii) states under Assumption 4.1 alone that
  $$\mathbb{E}[t_\epsilon] = \mathcal{O}\left(\log\left(\frac{1 + \mu_{\max}^2 + \sigma_{\max}^2}{\epsilon}\right)\right).$$
  On the two-node complete graph $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with symmetric doubly-stochastic consensus matrix $W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\rho(W - \frac{1}{2}\mathds{1}_2\mathds{1}_2^\top) = 1/2 < 1$), taking $u_0$ with the smooth strictly positive Lebesgue probability density $f(x) = \frac{\log 2}{2(|x| + 2)(\log(|x| + 2))^2}$ and independent $u_1 \sim \mathcal{N}(0, 1)$ satisfies Assumption 4.1, yet $\int_\Omega t_{1/2}(\omega)\,\mathrm{d}P(\omega) = +\infty$, so $t_{1/2}$ is not integrable. (Additionally, `appendix.tex:642` treats $\rho(W - \frac{1}{n}\mathds{1}_n\mathds{1}_n^\top) < 1$ as implying $\|W - \frac{1}{n}\mathds{1}_n\mathds{1}_n^\top\|_2 < 1$ at $t = 1$; `ExpectedConvergence.lean` proves Theorem 7.2(iii) for arbitrary consensus matrices without symmetry or single-step operator-norm $< 1$ assumptions via Gelfand's spectral radius formula.)
- **Lean counterexample**: `Papers.arxiv_2202_09398.exists_ppacRandomness_not_integrable_ppacConvTime` in `Papers/arxiv_2202_09398/HeavyTailCounterexample.lean`.
- **Amended theorems**: Under `Papers.arxiv_2202_09398.HasPPACFiniteSecondMoments`, `Papers.arxiv_2202_09398.integrable_ppacConvTimeRV`, `Papers.arxiv_2202_09398.integral_ppacConvTimeRV_le`, and `Papers.arxiv_2202_09398.integral_ppacConvTimeRV_isBigO` in `Papers/arxiv_2202_09398/ExpectedConvergence.lean`.

---

*Proof-internal typographical notes in `appendix.tex` (theorem statements unaffected)*:
- `appendix.tex:224` (proof of Lemma 6.5): inverts numerator and denominator when dividing the linear-combination equation from the preceding display; the proof of `exists_linear_recovery_of_case2` in `DeterministicRecovery.lean` divides directly by the nonzero scalar coefficient of $u_j$.
- `appendix.tex:377` (proof of Theorem 6.6): writes $2m - 1$ instead of the row count $s_{\max}$ of $\mathfrak{R}_{i,-j}^r$; since $\mathfrak{R}_{i,-j}^r$ has full row rank $s_{\max}$ and $\mathcal{S}_{-j} \succ 0$, $\Sigma_{\mathbf{Y}}$ is $s_{\max} \times s_{\max}$ positive definite and invertible (`posDef_mul_ppacSourceComplCov_mul_transpose` in `GaussianLeakage.lean`).

## Source & Attribution

- **Title**: *Provably Private Distributed Averaging Consensus: An Information-Theoretic Approach*
- **Author(s)**: Mohammad Fereydounian, Aryan Mokhtari, Ramtin Pedarsani, Hamed Hassani
- **Copyright**: Copyright © 2022 Mohammad Fereydounian, Aryan Mokhtari, Ramtin Pedarsani, Hamed Hassani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09398 (`arXiv:2202.09398v1`, submitted February 18, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the 2022 arXiv source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2202_09398.lean` (all paper-specific declarations live inside `namespace Papers.arxiv_2202_09398`).
- **Compiled source files**: `arxiv.tex` and `appendix.tex` (plus Figure 1 `leaf2.png`).
- **Simulation plots note**: Appendix A (*Simulations* in `appendix.tex`) presents numerical simulation plots (`graph.png`, `node_conv.png`, `total.png`, `measurefig.png`, `graph2.png`, `effect.png`); its mathematical claims (that every Hamiltonian graph — in particular $C_n$ — on $n \ge 5$ nodes contains no generalized leaf, and pure-noise variance monotonicity on cycle networks) are formalized in `GeneralizedLeaf.lean` and `CycleNetwork.lean`. Three statement discrepancies in Lemma B.4, Lemma B.5, and Theorem 7.2(iii) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Reused & Newly Added Shared Foundations

- **Existing `Mathlib`, `TauCeti`, and `PaperLib` carriers**:
  - `PaperLib.LinearAlgebra.Matrix.Substochastic` (`Matrix.completeConsensus`)
  - `PaperLib.LinearAlgebra.Matrix.Woodbury`
  - `PaperLib.InformationTheory.KullbackLeibler.{MutualInformation,MultivariateGaussian}` (`InformationTheory.mutualInfoRV`, `InformationTheory.multivariateGaussian`, `InformationTheory.klDiv_multivariateGaussian`)
  - `PaperLib.Probability.Queueing.HypoexponentialRate` (`Matrix.realSpectralRadius`)
  - `TauCeti.Probability.Distributions.Gaussian.{Multivariate,Affine,PDF}`, `TauCeti.Probability.Moments.Covariance` (`TauCeti.covMatrix`), and `TauCeti.Combinatorics.SimpleGraph.CycleGraph`
- **Paper-independent prerequisites added in `PaperLib/LinearAlgebra/Matrix/`**:
  - `PaperLib.LinearAlgebra.Matrix.PowerRootLimit`: Cayley–Hamilton minimal-polynomial degree and power-span bounds (`Matrix.natDegree_minpoly_le_card`, `Matrix.pow_mem_span_range_natDegree_minpoly`) and existence of the $t$-th root Euclidean norm limit $\lim_{t \to \infty} \|A^t v\|_2^{1/t}$ via generalized-eigenspace Bézout projections (`Matrix.exists_tendsto_norm_pow_mulVec_rpow`).
  - `PaperLib.LinearAlgebra.Matrix.ConsensusConvergence`: consensus average vector `Matrix.consensusVec`, Xiao–Boyd consensus matrix characterization $\lim_{t \to \infty} W^t = \frac{1}{|V|}\mathds{1}\mathds{1}^\top \iff W\mathds{1} = W^\top\mathds{1} = \mathds{1} \land \rho(W - \frac{1}{|V|}\mathds{1}\mathds{1}^\top) < 1$ (`Matrix.IsConsensusMatrix`, `Matrix.tendsto_pow_completeConsensus_iff_isConsensusMatrix`), asymptotic rate `Matrix.consensusAsymptoticRate`, and supremum rate identity `Matrix.sSup_consensusAsymptoticRate_eq_realSpectralRadius`.

## Mathematical Overview

1. **Off-Diagonal Walk Sparsity, Greedy Basis Pursuit & Mutual-Information Spanning (`BasisPursuit.lean`)**:
   - Formalizes off-diagonal support equivalence `SameOffDiagSupport` ($W \sim A_G$), exact walk-length zero/positivity bounds for $W^t$, greedy basis pursuit (`basisPursuit`, `basisPursuit_lemma`, `basisPursuit_lemma_fin`), the Radon–Nikodym PDF integral identity `toReal_mutualInfoRV_eq_integral_pdf_mul_log`, and linear-span invariance `mutualInfoRV_dotProduct_eq_of_mem_span` / `mutualInfoRV_pi_dotProduct_eq_of_span_eq`.
2. **PPAC Protocol Dynamics, Leakage Measures & Matrix-Vector Decomposition (`Defs.lean`, `MatrixDecomposition.lean`)**:
   - Formalizes Algorithm 1: neighbor choices `IsNeighborChoice`, pure-noise index set `PPACNoiseIdx` of cardinality $2|E| - |V|$ (`card_ppacNoiseIdx`), preparation fragment matrix `ppacFragmentMatrix`, initial consensus vector `ppacInit`, trajectory `ppacState`, local neighbor updates, and exact sum preservation across both phases.
   - Models Assumption 4.1 (`IsPPACRandomness`), Definition 4.2 (`ppacMeanMax`, `ppacVarMax`), finite- and infinite-horizon observed histories `ppacObsRV` and `ppacObsInfRV`, privacy leakage measures `ppacPrivacyLeakage` and `ppacPrivacyLeakageInf`, linear decomposition `ppacObsVec_eq_mulVec_ppacObsMatrix`, and linear independence of the $2\deg_G(i)$ stacked preparation rows (`linearIndependent_ppacPrepMatrix_rows`).
3. **Informative Sequences, Horizon Bounds & Deterministic Recovery (`InformativeSequence.lean`, `InformativeHorizon.lean`, `DeterministicRecovery.lean`)**:
   - Formalizes Definition 6.1 (`ppacInformativeSeq`, `ppacInformativeCount`, `ppacLastInformativeTime`, `ppacInformativeMatrix`, `ppacInformativeSubmatrix`, full row rank, and the Case 1 / Case 2 rank dichotomy).
   - Proves Theorem 6.2 (`ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs`, `ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs`, `ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge`), Proposition 6.3 (`ppacLastInformativeTime_le_natDegree_minpoly_sub_one`), Proposition 6.4 (`ppacFirstHeardTime_eq_dist`, `eccent_sub_two_le_ppacLastInformativeTime`), and Lemma 6.5 together with its Case 1 measure-theoretic converse (`canDeterministicallyRecover_iff_case2`).
4. **Gaussian Mutual Information, Covariance Leakage & Generalized Leaves (`GaussianMutualInfo.lean`, `GaussianLeakage.lean`, `GeneralizedLeaf.lean`)**:
   - Proves Lemma B.3 (`integral_centered_mulVec_eq_trace_mul_covMatrix`), disproves the literal unscaled-signal statement of Lemma B.4 (`not_mutualInfoRV_unrepaired_lemma_b4`) and proves the amended formula (`mutualInfoRV_add_smul_gaussian`), establishes strict variance positivity and positive definiteness under `IsPPACRandomness` + `IsPPACGaussian`, and proves Loewner-order variance monotonicity (`mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge`).
   - Formalizes Definition 6.7 + Figure 1 (`IsGeneralizedLeaf`, `HasGeneralizedLeaf`), proves deterministic linear recovery at $t = 0$ and infinite leakage on any generalized leaf, proves the rank-preservation core of Theorem 6.8 (`rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf`), and proves that every Hamiltonian graph — in particular $C_n$ — on $n \ge 5$ vertices has no generalized leaf (`not_hasGeneralizedLeaf_of_isHamiltonian`, `not_hasGeneralizedLeaf_cycleGraph`).
5. **Convergence Time, Heavy-Tail Counterexample, Expected Convergence & Synthesis (`ConvergenceTime.lean`, `HeavyTailCounterexample.lean`, `ExpectedConvergence.lean`, `PrivacySynthesis.lean`, `CycleNetwork.lean`)**:
   - Formalizes Definition 7.1 (`ppacConvTime`), disproves unguarded Lemma B.5 on a genuinely contracting trajectory in $\mathbb{R}^2$ (`not_lemma_b5_unrepaired`) and proves sharp ceiling bounds (`seqConvTime_le_ceil_of_le_one`, `seqConvTime_le_max_ceil`), proves Theorem 7.2(i)–(ii) (`tendsto_ppacState_consensusVec`, `surjective_ppacInit`, `sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius`), refutes heavy-tailed integrability under Assumption 4.1 alone (`exists_ppacRandomness_not_integrable_ppacConvTime`), and proves amended Theorem 7.2(iii) (`integrable_ppacConvTimeRV`, `integral_ppacConvTimeRV_le`, `integral_ppacConvTimeRV_isBigO`) under `HasPPACFiniteSecondMoments` via Gelfand's spectral radius formula.
   - Proves Theorem 6.6 (`ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`, `ppacPrivacyLeakage_le_of_ppacSourceVar_ge`), the sharp deterministic-privacy equivalence (`not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover`), Theorem 5.1 (`ppac_main_theorem`), and joint satisfiability of all hypotheses on $G = C_5$ (`exists_cycleGraph_five_ppac_witness`).

## Source-to-Lean Correspondence

All paper-specific declarations below are in `namespace Papers.arxiv_2202_09398` unless prefixed with `Matrix.` (`PaperLib.LinearAlgebra.Matrix`).

| Paper Item (the source archive) | Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Eqs. (4)–(5) | `PaperLib/LinearAlgebra/Matrix/{PowerRootLimit,ConsensusConvergence}.lean`, `BasisPursuit.lean` | `SameOffDiagSupport`, `pow_apply_eq_zero_of_lt_dist`, `pow_dist_apply_pos_of_reachable`, `Matrix.natDegree_minpoly_le_card`, `Matrix.pow_mem_span_range_natDegree_minpoly`, `Matrix.tendsto_pow_completeConsensus_iff_isConsensusMatrix`, `Matrix.sSup_consensusAsymptoticRate_eq_realSpectralRadius` |
| Sec. 2 Eq. (2), App. B.2 Lemmas B.1 & B.2 | `BasisPursuit.lean` | `toReal_mutualInfoRV_eq_integral_pdf_mul_log`, `basisPursuit_lemma`, `basisPursuit_lemma_fin`, `mutualInfoRV_dotProduct_eq_of_mem_span`, `mutualInfoRV_pi_dotProduct_eq_of_span_eq` |
| Secs. 3–4 & 6.1, Alg. 1, Assump. 4.1, Defs. 4.2 & 4.3, Eqs. (11)–(17) | `Defs.lean`, `MatrixDecomposition.lean` | `IsNeighborChoice`, `card_ppacNoiseIdx`, `ppacFragmentMatrix`, `ppacInit`, `ppacState`, `sum_ppacState`, `IsPPACRandomness`, `ppacPrivacyLeakage`, `ppacPrivacyLeakageInf`, `ppacObsVec_eq_mulVec_ppacObsMatrix`, `linearIndependent_ppacPrepMatrix_rows` |
| Sec. 6.2, Def. 6.1, Thm. 6.2, Props. 6.3 & 6.4, Lemma 6.5 | `InformativeSequence.lean`, `InformativeHorizon.lean`, `DeterministicRecovery.lean` | `ppacInformativeSeq`, `ppacInformativeCount`, `ppacLastInformativeTime`, `ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs`, `ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs`, `ppacLastInformativeTime_le_natDegree_minpoly_sub_one`, `ppacFirstHeardTime_eq_dist`, `eccent_sub_two_le_ppacLastInformativeTime`, `exists_linear_recovery_of_case2`, `canDeterministicallyRecover_iff_case2` |
| App. B.6, Lemmas B.3 & B.4 | `GaussianMutualInfo.lean`, `GaussianLeakage.lean` | `integral_centered_mulVec_eq_trace_mul_covMatrix`, `not_mutualInfoRV_unrepaired_lemma_b4`, `mutualInfoRV_add_smul_gaussian`, `IsPPACGaussian`, `mutualInfoRV_mulVec_ppacSourceRV_of_isPPACGaussian`, `mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge` |
| Sec. 6.2 Def. 6.7 (Fig. 1 `leaf2.png`), Thm. 6.8, App. A | `GeneralizedLeaf.lean`, `PrivacySynthesis.lean` | `IsGeneralizedLeaf`, `HasGeneralizedLeaf`, `exists_linear_recovery_obsZero_of_isGeneralizedLeaf`, `ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf`, `rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf`, `not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover`, `not_hasGeneralizedLeaf_of_isHamiltonian`, `not_hasGeneralizedLeaf_cycleGraph` |
| Sec. 6.2 Thm. 6.6, Sec. 5 Thm. 5.1, `C_5` witness | `PrivacySynthesis.lean`, `CycleNetwork.lean` | `ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`, `ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian`, `ppacPrivacyLeakage_le_of_ppacSourceVar_ge`, `ppac_main_theorem`, `isPPACRandomness_pi_gaussianReal`, `exists_cycleGraph_five_ppac_witness` |
| Sec. 7 & App. B.8, Def. 7.1, Lemma B.5, Thm. 7.2 | `ConvergenceTime.lean`, `HeavyTailCounterexample.lean`, `ExpectedConvergence.lean` | `ppacConvTime`, `not_lemma_b5_unrepaired`, `seqConvTime_le_ceil_of_le_one`, `seqConvTime_le_max_ceil`, `tendsto_ppacState_consensusVec`, `sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius`, `exists_ppacRandomness_not_integrable_ppacConvTime`, `HasPPACFiniteSecondMoments`, `integrable_ppacConvTimeRV`, `integral_ppacConvTimeRV_le`, `integral_ppacConvTimeRV_isBigO` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2202_09398/BasisPursuit.lean` | 650 |
| `Papers/arxiv_2202_09398/Defs.lean` | 738 |
| `Papers/arxiv_2202_09398/MatrixDecomposition.lean` | 435 |
| `Papers/arxiv_2202_09398/InformativeSequence.lean` | 715 |
| `Papers/arxiv_2202_09398/InformativeHorizon.lean` | 485 |
| `Papers/arxiv_2202_09398/DeterministicRecovery.lean` | 473 |
| `Papers/arxiv_2202_09398/GaussianMutualInfo.lean` | 622 |
| `Papers/arxiv_2202_09398/GaussianLeakage.lean` | 548 |
| `Papers/arxiv_2202_09398/GeneralizedLeaf.lean` | 612 |
| `Papers/arxiv_2202_09398/ConvergenceTime.lean` | 504 |
| `Papers/arxiv_2202_09398/HeavyTailCounterexample.lean` | 496 |
| `Papers/arxiv_2202_09398/ExpectedConvergence.lean` | 696 |
| `Papers/arxiv_2202_09398/PrivacySynthesis.lean` | 667 |
| `Papers/arxiv_2202_09398/CycleNetwork.lean` | 434 |
| `Papers/arxiv_2202_09398.lean` | 92 |
| **Total (`Papers/arxiv_2202_09398*`)** | **8,167** |
