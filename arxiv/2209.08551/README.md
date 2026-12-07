# Matrix-Valued Gabor Frames over LCA Groups for Operators (`arXiv:2209.08551`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Matrix-Valued Gabor Frames over LCA Groups for Operators"* by Jyoti, Lalit Kumar Vashisht, and Uttam Kumar Sinha (`arXiv:2209.08551v2`, submitted 2022-09-18, updated 2023-02-08).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Jyoti, Lalit Kumar Vashisht, and Uttam Kumar Sinha, *"Matrix-Valued Gabor Frames over LCA Groups for Operators"* (`arXiv:2209.08551v2`, submitted 2022-09-18, updated 2023-02-08).

### 1. Theorem 3.14 (`main.tex`, line 574) — Missing Left $\mathcal{M}_n(\mathbb{C})$-Linearity Hypothesis on $\Omega$

- **Source statement**: Theorem 3.14 states that for a hyponormal operator $\Theta$ on $L^2(G, \mathbb{C}^{n\times n})$ and a family $\{\Phi_l\}_{l\in\Lambda_0} \subset L^2(G, \mathbb{C}^{n\times n})$, the Gabor family $\{E_m T_k \Phi_l\}$ is a $(\Theta, \Theta^*)$-Gabor frame for $L^2(G, \mathbb{C}^{n\times n})$ if and only if there exist an orthonormal basis $\{\chi_{l,k,m}\}$ of $\ell^2(\Lambda_0 \times \Lambda \times \Lambda', \mathcal{M}_n(\mathbb{C}))$ and a bounded $\mathbb{C}$-linear operator $\Omega : \ell^2(\Lambda_0 \times \Lambda \times \Lambda', \mathcal{M}_n(\mathbb{C})) \to L^2(G, \mathbb{C}^{n\times n})$ such that $\Omega(\chi_{l,k,m}) = E_m T_k \Phi_l$ and
  $$\operatorname{Re}\operatorname{tr}\langle \Theta\Theta^*\mathbf{f}, \mathbf{f}\rangle = \operatorname{Re}\operatorname{tr}\langle \Omega\Omega^*\mathbf{f}, \mathbf{f}\rangle = \operatorname{Re}\operatorname{tr}\langle \Theta^*\Theta\mathbf{f}, \mathbf{f}\rangle \qquad \forall\,\mathbf{f} \in L^2(G, \mathbb{C}^{n\times n}).$$
- **Note**: In the proof (`main.tex`, lines 617–624), the authors compute
  $$\Omega^*(\mathbf{f}) = \sum_{l,k,m} \langle \mathbf{f}, \Omega(\chi_{l,k,m})\rangle\,\chi_{l,k,m}$$
  by invoking $\langle \Omega^*(\mathbf{f}), \chi_{l,k,m}\rangle = \langle \mathbf{f}, \Omega(\chi_{l,k,m})\rangle$ for the *matrix-valued* inner product $\langle \cdot, \cdot \rangle$. For $n \ge 2$, a bounded $\mathbb{C}$-linear operator $\Omega$ is not necessarily left $\mathcal{M}_n(\mathbb{C})$-linear ($\Omega(M c) = M \Omega(c)$ for $M \in \mathcal{M}_n(\mathbb{C})$), so its Hilbert-space adjoint $\Omega^*$ need not be a matrix-inner-product adjoint with $\langle \Omega^*(\mathbf{f}), \chi_{l,k,m}\rangle = \langle \mathbf{f}, \Omega(\chi_{l,k,m})\rangle$.
- **Counterexample & Formalization**: In [`ThetaGaborCharacterization.lean`](Papers/arxiv_2209_08551/ThetaGaborCharacterization.lean), `theorem_3_14_literal_counterexample` constructs an explicit counterexample for $n = 2$ on $G = \mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $\Lambda_0 = \{*\}$, $\Lambda = \frac{1}{8}\mathbb{Z}/\mathbb{Z}$, $\Lambda' = 8\mathbb{Z}$: an orthonormal basis $\chi$ of $\ell^2(\Lambda_0 \times \Lambda \times \Lambda', \mathcal{M}_2(\mathbb{C}))$, an orthogonal projection $\Theta$ onto the $(0,1)$-entry subspace (0-indexed; which is hyponormal), a non-zero $(0,1)$-entry window $\Phi$, and a bounded $\mathbb{C}$-linear operator $\Omega$ satisfying $\Omega(\chi_{l,k,m}) = E_{8m} T_k \Phi_l$ and $\operatorname{Re}\operatorname{tr}\langle \Theta\Theta^*\mathbf{f}, \mathbf{f}\rangle = \operatorname{Re}\operatorname{tr}\langle \Omega\Omega^*\mathbf{f}, \mathbf{f}\rangle = \operatorname{Re}\operatorname{tr}\langle \Theta^*\Theta\mathbf{f}, \mathbf{f}\rangle$ for all $\mathbf{f}$, while $\{E_{8m} T_k \Phi_l\}$ is not a $(\Theta, \Theta^*)$-Gabor frame for $L^2(\mathbb{T}, \mathbb{C}^{2\times 2})$ (because the matrix inner product $\langle E_{8m}T_k\Phi_l, \mathbf{f}_0\rangle = \int (E_{8m}T_k\Phi_l)(x)\mathbf{f}_0(x)^*\,d\mu(x)$ pairs the $(0,1)$-entry of $\Phi_l$ with the $(1,1)$-entry of $\mathbf{f}_0$, so choosing $\mathbf{f}_0$ supported in the $(1,1)$-entry yields $\Theta\mathbf{f}_0 = 0$ while $\sum_{k,m}\|\langle E_{8m}T_k\Phi_l, \mathbf{f}_0\rangle\|_F^2 = \|\phi_1\|^2 > 0$, violating the upper frame bound). Theorem `theorem_3_14_thetaGaborFrame_iff_synthesis` proves the characterization under the restored left $\mathcal{M}_n(\mathbb{C})$-equivariance hypothesis $\Omega(M \cdot \delta_{l,k,m}) = M\,\Omega(\delta_{l,k,m})$ on matrix-unit generators.

### 2. Theorem 4.1(ii) (`main.tex`, line 642) — Division by Zero at $\eta = 0$

- **Source statement**: Theorem 4.1(ii) assumes $\lambda, \mu, \eta \in \mathbb{R}$ with $\lambda < 1/2$, $\mu \ge 0$, $\eta \ge 0$, and writes the frame-bound condition as
  $$\frac{(1 - 2\lambda)\gamma_0 - 2\mu}{2\eta} > \frac{\|\Theta\|^2}{m_0^2}.$$
- **Note**: At $\eta = 0$ (which is explicitly permitted by $\eta \ge 0$), the left-hand side divides by $2\eta = 0$.
- **Formalization**: In [`Perturbation.lean`](Papers/arxiv_2209_08551/Perturbation.lean), `theorem_4_1_perturbation` states the equivalent cleared-denominator condition
  $$0 < \left(\frac{1}{2} - \lambda\right)\gamma_0 - \mu - \eta\,\frac{\|\Theta\|^2}{m_0^2},$$
  which holds across the full range $\eta \ge 0$ (including $\eta = 0$), and `theorem_4_1_perturbation_of_div` deduces it directly from the source paper's quotient inequality whenever $0 < \eta$.

### 3. Examples 4.2 and 4.4 (`main.tex`, lines 756–760 and 809–812) — Entry Window Index Typo in Intermediate Sum

- **Source statement**: In the intermediate calculation of the lower frame bound for $n = 2$ with windows
  $$\widetilde{\Phi}_l(x) = \begin{pmatrix} \tilde{\phi}_l(x) & \tilde{\phi}_{3-l}(x) \\ \tilde{\phi}_l(x) & \tilde{\phi}_{3-l}(x) \end{pmatrix}, \qquad \Psi_l(x) = \begin{pmatrix} \psi_l(x) & \psi_{3-l}(x) \\ \psi_l(x) & \psi_{3-l}(x) \end{pmatrix} \quad (l \in \{1, 2\}),$$
  the source text writes $\tilde{\phi}_l$ (respectively $\psi_l$) in all four matrix-entry inner products rather than $\tilde{\phi}_l$ in the first column and $\tilde{\phi}_{3-l}$ in the second column.
- **Note**: Because the second column of $\widetilde{\Phi}_l$ (respectively $\Psi_l$) has entries $\tilde{\phi}_{3-l}$ (respectively $\psi_{3-l}$), the second-column inner products involve $\tilde{\phi}_{3-l}$ (respectively $\psi_{3-l}$). Summing over $l \in \{1, 2\}$ permutes $\{1, 2\}$ via $l \mapsto 3 - l$, so the total lower frame bound $\frac{2}{5}\|\mathbf{f}\|^2$ (respectively $\frac{14}{25}\|\mathbf{f}\|^2$) is unaffected.
- **Formalization**: In [`Perturbation.lean`](Papers/arxiv_2209_08551/Perturbation.lean), `example_4_2_perturbation` and `example_4_4_sum` formalize the exact matrix-entry sums with $l$ in the first column and $3 - l$ in the second column, obtaining the stated bounds.

## Source & Attribution

- **Title**: *Matrix-Valued Gabor Frames over LCA Groups for Operators*
- **Author(s)**: Jyoti, Lalit Kumar Vashisht, Uttam Kumar Sinha
- **Copyright**: Copyright © 2022 Jyoti, Lalit Kumar Vashisht, Uttam Kumar Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08551 (`arXiv:2209.08551v2`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every declaration is placed inside `namespace Papers.arxiv_2209_08551`, built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (Pontryagin duality, Haar measure, Frobenius matrix spaces, Hilbert frames, and hyponormal operators), and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All 23 numbered items in `arXiv:2209.08551` (4 definitions, 4 propositions, 4 theorems, 5 examples, and 6 remarks) are formalized, together with exact statement refinements documented in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Items | Key Declarations (`Papers.arxiv_2209_08551`) |
|:--- |:--- |:--- |
| [`MatrixL2.lean`](Papers/arxiv_2209_08551/MatrixL2.lean) | Sections 1 & 2.1, Definition 2.1 | `IsKFrame`, `IsThetaFrame`, `IsKFrame.isBesselFamily`, `isKFrame_id_iff`, `IsThetaFrame.isKFrame`, `entryLp`, `ofEntryLp`, `matrixInner`, `trace_matrixInner`, `inner_eq_trace_matrixInner`, `frobenius_norm_matrixInner_le`, `leftMulCLM`, `rightMulCLM`, `IsMatrixInnerAdjointable`, `isHyponormal_iff_re_trace_matrixInner` |
| [`GaborOperators.lean`](Papers/arxiv_2209_08551/GaborOperators.lean) | Section 2 & Section 2.2, Definition 2.2 | `IsLCALattice`, `IsLCALattice.pontryaginAnnihilator`, `IsLatticeFundamentalDomain`, `lcaTranslate`, `lcaModulate`, `lcaModulate_lcaTranslate_comm`, `matrixGaborAtom`, `IsMatrixBesselFamily`, `IsMatrixFrame`, `IsMatrixGaborFrame`, `matrixAnalysisCLM`, `matrixSynthesisCLM`, `matrixFrameCLM`, `IsMatrixFrame.frameEquiv` |
| [`TorusBenchmark.lean`](Papers/arxiv_2209_08551/TorusBenchmark.lean) | Example 2.3 | `torusLattice8`, `torusDualLattice8`, `torusWindow1`, `torusWindow2`, `isTightFrame_torusWindow1`, `isTightFrame_torusWindow2`, `torusAntidiagWindows`, `isMatrixTightGaborFrame_torusAntidiag` |
| [`ThetaGaborExistence.lean`](Papers/arxiv_2209_08551/ThetaGaborExistence.lean) | Section 3: Definition 3.1, Remarks 3.2–3.3, Propositions 3.4–3.5, Remark 3.6, Proposition 3.7, Theorem 3.8, Example 3.9, Remark 3.10 | `IsMatrixThetaFrame`, `IsMatrixThetaGaborFrame`, `IsMatrixThetaTightGaborFrame`, `remark_3_2_non_standard_gabor_frame`, `remark_3_3_gabor_frame_not_theta_frame`, `IsMatrixGaborFrame.isMatrixThetaGaborFrame_of_boundedBelow`, `IsMatrixThetaFrame.isHyponormal`, `isThetaFrame_map_hyponormal_scalar`, `remark_3_6_non_adjointable_hyponormal_counterexample`, `IsMatrixGaborFrame.map_hyponormal_of_adjointable`, `exists_matrixThetaTightGaborFrame_of_parseval`, `exists_matrixThetaTightGaborFrame_circle`, `example_3_9_real_theta_gabor_frame`, `remark_3_10_non_adjointable_converse_fails` |
| [`ThetaGaborCharacterization.lean`](Papers/arxiv_2209_08551/ThetaGaborCharacterization.lean) | Section 3: Example 3.11, Proposition 3.12, Remark 3.13, Theorem 3.14 | `torusSwapOp`, `torusCol2ProjOp`, `isMatrixThetaTightGaborFrame_torusAntidiag_swap`, `not_exists_isMatrixThetaFrame_torusCol2ProjOp_comp_swap`, `IsMatrixThetaGaborFrame.comp_of_adjointable_hyponormal_gabor`, `remark_3_13_commutativity_necessary`, `theorem_3_14_thetaGaborFrame_iff_synthesis`, `theorem_3_14_literal_counterexample` |
| [`Perturbation.lean`](Papers/arxiv_2209_08551/Perturbation.lean) | Section 4: Theorem 4.1, Example 4.2, Theorem 4.3, Example 4.4, Remark 4.5 | `theorem_4_1_perturbation`, `theorem_4_1_perturbation_of_div`, `example_4_2_perturbation`, `theorem_4_3_sum`, `example_4_4_sum`, `remark_4_5_window_splitting` |
