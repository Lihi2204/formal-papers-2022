# Formalization of *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer* (`arXiv:2212.00020v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer*
- **Author(s)**: Ce Wang
- **Copyright**: Copyright © 2022 Ce Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00020 (`arXiv:2212.00020v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks of Ce Wang's preprint `arXiv:2212.00020v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, custom axioms, or external pillars.

All paper-specific definitions, theorems, and instances reside inside `namespace Papers.arxiv_2212_00020` and are re-exported from [Papers/arxiv_2212_00020.lean](Papers/arxiv_2212_00020/Umbrella.lean). Reusable hypercube continuous-time quantum walk and antipodal perfect state transfer results are formalized independently in `PaperLib.Combinatorics.SpectralGraph.HypercubeStateTransfer` and bridged directly to the Bernoulli-functional model in [HypercubeBridge.lean](Papers/arxiv_2212_00020/HypercubeBridge.lean).

One minor index discrepancy in the unnumbered Corollary of Subsection 3.1 (Equation `(3.7)` of `arXiv:2212.00020v1`, which writes $\mathbb{N}_L = \{0, \dots, L\}$ instead of $\mathbb{N}_{L+1} = \{0, \dots, L+1\}$ in the spectrum formula for $\Delta_L$) is documented below under `## Formalization Notes`, accompanied by compiling Lean counterexamples and the repaired spectrum and eigenspace theorems.

---

## Formalization Notes

1. **Index set of the Laplacian spectrum in Subsection 3.1 (unnumbered Corollary, Equation `(3.7)`)**

   - **Compiled source location**: Ce Wang, *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer*, `arXiv:2212.00020v1`, Subsection 3.1, unnumbered Corollary immediately following Theorem 3.4, Equation `(3.7)` (`main.tex:416–423`).
   - **Mathematical observation**: In Section 1 (`main.tex:140`), $\mathbb{N}_L$ is defined as $\{0, 1, \dots, L\}$ (and in Section 3, `main.tex:252`, $L \ge 0$ is any fixed nonnegative integer). In Theorem 3.4 (`eq-3-5`), the diagonal representation of $\Delta_L$ on $\mathfrak{h}_L$ has eigenvalues $2(L + 1 - \#(\sigma))$ as $\sigma$ ranges over $\Gamma_L = \mathcal{P}(\mathbb{N}_L)$. Because $\#(\sigma)$ takes all values in $\{0, 1, \dots, L + 1\}$, the quantity $L + 1 - \#(\sigma)$ ranges over $\mathbb{N}_{L+1} = \{0, 1, \dots, L + 1\}$ rather than $\mathbb{N}_L = \{0, 1, \dots, L\}$. In particular, for $\sigma = \emptyset \in \Gamma_L$ ($\#(\emptyset) = 0$), the unit vector $\widehat{Z}^{(L)}_\emptyset \in \mathfrak{h}_L$ satisfies $\Delta_L \widehat{Z}^{(L)}_\emptyset = 2(L + 1)\widehat{Z}^{(L)}_\emptyset$, so $2(L + 1) \in \mathrm{Spec}(\Delta_L)$, whereas $2k \le 2L < 2(L + 1)$ for every $k \in \mathbb{N}_L$. For instance, when $L = 0$, $\Delta_0 = I - \Xi_0$ on the $2$-dimensional space $\mathfrak{h}_0$ has eigenvalues $\{0, 2\}$, while $\{2k \mid k \in \mathbb{N}_0\} = \{0\}$. Likewise, the eigenspace description in the second sentence of the Corollary omits $k = L + 1$ (corresponding to $\sigma = \emptyset$, $\#(\sigma) = 0$).
   - **Lean counterexamples & repaired statements** (`Papers/arxiv_2212_00020/LaplacianSpectrum.lean`, standard Lean axioms only):
     - `Papers.arxiv_2212_00020.erratum_spectrum_laplacianL_ne`: proves for every valid parameter sequence $\theta$ ($0 < \theta_n < 1$) and every $L \in \mathbb{N}$ that $2(L + 1) \in \mathrm{spectrum}\ \mathbb{C}\ (\mathrm{laplacianL}\ \theta\ h\theta\ L)$, $2(L + 1) \notin \{2k \mid k \in \mathrm{natPrefix}\ L\}$, and $\mathrm{spectrum}\ \mathbb{C}\ (\mathrm{laplacianL}\ \theta\ h\theta\ L) \neq \{2k \mid k \in \mathrm{natPrefix}\ L\}$.
     - `Papers.arxiv_2212_00020.erratum_spectrum_laplacianL_zero` and `Papers.arxiv_2212_00020.erratum_spectrum_laplacianL_fair_zero`: concrete $L = 0$ counterexamples (for arbitrary $\theta$ and for $\theta_n = 1/2$, respectively).
     - `Papers.arxiv_2212_00020.spectrum_laplacianL_eq` and `Papers.arxiv_2212_00020.eigenspace_laplacianL_eq`: prove the repaired spectrum identity $\mathrm{Spec}(\Delta_L) = \{2k \mid k \in \mathbb{N}_{L+1}\}$ and the exact eigenspace decomposition for every $k \in \mathbb{N}_{L+1}$.

---

## Module & Section Correspondence

| Source Section (`arXiv:2212.00020v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Equations `(1.1)`–`(1.2)`) & Section 2 (Equations `(2.1)`–`(2.5)`, Kolmogorov measure, $L^2(\Omega, \mathscr{F}, P)$ ONB, infinite-dimensionality, canonical Bernoulli product bridges) | [BernoulliSpace.lean](Papers/arxiv_2212_00020/BernoulliSpace.lean) | `Gamma`, `natPrefix`, `GammaL`, `Spin`, `BernoulliSpace`, `uncountable_bernoulliSpace`, `coordProj`, `bernoulliSigma`, `bernoulliSigma_eq_pi`, `spinMeasure_eq_bernoulliMeasure`, `bernoulliSpaceMeasurableEquiv`, `measurePreserving_bernoulliSpaceMeasurableEquiv`, `bernoulliMeasure`, `bernoulliMeasure_cylinder`, `existsUnique_bernoulliMeasure`, `bernoulliMeasure_map_tuple`, `existsUnique_bernoulliMeasure_tuple`, `BernoulliL2`, `stdSpinFun`, `walshFun`, `walshL2`, `inner_walshL2`, `orthonormal_walshL2`, `orthogonal_span_walshL2_eq_bot`, `canonicalBasis`, `not_finiteDimensional_bernoulliL2` |
| Section 2 (Lemmas 2.1–2.3, Remark 2.1, Equations `(2.6)`–`(2.8)`, Equation `(3.1)`) | [UnitaryInvolutions.lean](Papers/arxiv_2212_00020/UnitaryInvolutions.lean) | `shiftEquiv`, `shiftOp`, `shiftOp_walshL2`, `shiftOp_walshL2_indicator`, `adjoint_shiftOp`, `shiftOp_mul_self`, `shiftOp_comm`, `shiftProd`, `shiftProd_walshL2`, `bernoulliSubspace`, `zVecL`, `canonicalBasisL`, `finrank_bernoulliSubspace`, `shiftProd_mem_bernoulliSubspace`, `shiftOp_mem_bernoulliSubspace`, `shiftOpL`, `adjoint_shiftOpL`, `shiftOpL_mul_self` |
| Subsection 3.1 (Equation `(3.2)`, Proposition 3.1, Theorem 3.2, Proposition 3.3, Theorem 3.4, Corollary `(3.7)`) | [LaplacianSpectrum.lean](Papers/arxiv_2212_00020/LaplacianSpectrum.lean) | `laplacianL`, `isSelfAdjoint_laplacianL`, `signCoeff`, `hatShiftOpL`, `hatShiftOpL_mul`, `hatWalshVec`, `inner_hatWalshVec`, `hatWalshBasis`, `shiftOpL_hatWalshVec`, `laplacianL_hatWalshVec`, `laplacianL_eq_sum_dirac`, `spectrum_laplacianL_eq`, `eigenspace_laplacianL_eq`, `erratum_spectrum_laplacianL_ne`, `erratum_spectrum_laplacianL_zero`, `erratum_spectrum_laplacianL_fair_zero` |
| Subsection 3.2 & Section 4 (Proposition 3.6, Definition 3.1, Theorems 3.7–3.10, Proposition 3.11, Equation `(4.2)`) | [QuantumWalk.lean](Papers/arxiv_2212_00020/QuantumWalk.lean) | `inner_zVecL_hatWalshVec`, `inner_hatWalshVec_zVecL`, `ctqwUnitary`, `ctqwUnitary_hatWalshVec`, `ctqwUnitary_eq_sum_dirac`, `ctqwState`, `norm_ctqwState`, `ctqwProb`, `sum_ctqwProb_eq_one`, `ctqwUnitary_pi`, `ctqwUnitary_add_pi`, `ctqwState_add_pi`, `ctqwProb_vacuum`, `ctqwProb_vacuum_half_pi`, `timeAvgProb`, `SigmaOne`, `timeAvgProb_vacuum`, `AreSymmetricNodes`, `IsSymmetricNodeFun`, `timeAvgProb_vacuum_symm`, `card_SigmaOne`, `timeAvgProb_vacuum_empty`, `timeAvgProb_vacuum_natPrefix`, `tendsto_cesaro_ctqwProb` |
| Subsections 3.3–3.4 (Proposition 3.12, $(L+1)$-regularity, Definition 3.2, Theorems 3.14–3.15, Remark 3.1, Theorem 3.16, Corollary 3.17, witnesses) | [GraphAndTransfer.lean](Papers/arxiv_2212_00020/GraphAndTransfer.lean) | `cubeGraph`, `cubeGraph_adj_iff_existsUnique`, `cubeGraph_neighborFinset`, `cubeGraph_degree`, `cubeGraph_isRegularOfDegree`, `GraphFunSpace`, `fourierIso`, `graphLaplacian`, `graphLaplacian_apply`, `graphLaplacian_apply_eq_sub_sum`, `conj_shiftOpL`, `conj_laplacianL_eq_graphLaplacian`, `conj_ctqwUnitary_eq_exp_graphLaplacian`, `HasPerfectStateTransfer`, `ctqwUnitary_half_pi_zVecL`, `perfectStateTransfer_tfae`, `hasPerfectStateTransfer_half_pi_compl`, `biasedBernoulliSeq`, `intendedDomainWitness_L2` |
| Subsections 3.2–3.4 (group structure on $(\Gamma_L, \triangle)$ and canonical bridges to Mathlib `SimpleGraph.lapMatrix` & PaperLib `SimpleGraph.hypercubeGraph` / `SimpleGraph.quantumWalk` / `SimpleGraph.HasPerfectStateTransferAt`) | [HypercubeBridge.lean](Papers/arxiv_2212_00020/HypercubeBridge.lean) | `gammaL_symmDiff_group_laws`, `cubeGraphIsoHypercube`, `graphLaplacian_apply_eq_lapMatrix_mulVec`, `lapMatrix_cubeGraph_eq_sub_adjMatrix`, `exp_graphLaplacian_basis_apply`, `inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk`, `inner_ctqwUnitary_zVecL_eq_hypercube_quantumWalk`, `norm_inner_ctqwUnitary_eq_norm_quantumWalk`, `hasPerfectStateTransfer_iff_cubeGraph_hasPerfectStateTransferAt`, `cubeGraph_hasPerfectStateTransferAt_half_pi`, `cubeGraph_isPeriodicGraph` |
