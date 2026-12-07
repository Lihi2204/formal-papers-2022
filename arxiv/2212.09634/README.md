# On the Synchronization of the Kuramoto-Type Model of Oscillators with Lossy Couplings (`arXiv:2212.09634v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2212.09634v1`, proved solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorem axioms, and zero conditional open-conjecture assumptions.

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing `arXiv:2212.09634v1` (*"On the synchronization of the Kuramoto-type model of oscillators with lossy couplings"*, Yemi Ojo, Khaled Laib, and Ioannis Lestas). Each item below is accompanied by a compiling counterexample on genuine `LossyKuramotoNetwork` carriers in `Papers/arxiv_2212_09634/Examples.lean`.

---

### 1. Proposition 2 (Appendix C, Eq. (15) and Eq. (16)): Symmetric Incidence Factorization vs. Non-Symmetric Jacobian

- **Source statement (`arXiv:2212.09634v1`, Appendix C, Proposition 2)**: For a fixed point $\delta^*$, the Jacobian $\tilde{\mathcal{L}}(\delta^*)$ defined in Appendix A is written simultaneously as
  $$\tilde{\mathcal{L}}(\delta^*) = \mathcal{B}\,\mathrm{diag}\!\left(\sqrt{a_{ij}^2 + b_{ij}^2}\,\cos(\delta^*_{ij} - \psi_{ij})\right)\mathcal{B}^\top \qquad \text{(Eq. (15))}$$
  and in expanded form as
  $$\tilde{\mathcal{L}}(\delta^*) = \mathcal{B}\,\mathrm{diag}(b_{ij}\cos\delta^*_{ij})\,\mathcal{B}^\top + \hat{\mathbf{B}}\,\mathrm{diag}(a_{ij}\sin\delta^*_{ij})\,\mathcal{B}^\top \qquad \text{(Eq. (16))}.$$
- **Note**: For any signed incidence matrix $\mathcal{B}$ and diagonal matrix $D$, the product $\mathcal{B} D \mathcal{B}^\top$ is symmetric ($(\mathcal{B} D \mathcal{B}^\top)^\top = \mathcal{B} D \mathcal{B}^\top$). By contrast, differentiating $H_i(\delta)$ yields off-diagonal entries $\tilde{\mathcal{L}}_{ij}(\delta^*) = -\sqrt{a_{ij}^2 + b_{ij}^2}\cos(\delta^*_i - \delta^*_j - \psi_{ij})$ and $\tilde{\mathcal{L}}_{ji}(\delta^*) = -\sqrt{a_{ij}^2 + b_{ij}^2}\cos(\delta^*_j - \delta^*_i - \psi_{ij})$ (as derived in Appendix C), which differ whenever $a_{ij}\sin(\delta^*_i - \delta^*_j) \ne 0$ because $\delta^*_{ji} = -\delta^*_{ij}$ while $\psi_{ji} = +\psi_{ij} > 0$. Consequently, Eq. (15) does not agree with $\tilde{\mathcal{L}}(\delta^*)$ at equilibria with non-zero edge phase differences, whereas Eq. (16) and the entrywise formulas in Appendix C hold for every phase vector and edge orientation.
- **Formalization & counterexample**:
  - Expanded formula proved unconditionally: `Papers.arxiv_2212_09634.LossyKuramotoNetwork.jacobianLaplacian_eq_expanded` (`Papers/arxiv_2212_09634/Laplacian.lean`).
  - Counterexample to Eq. (15) across all orientations $\mathcal{B}$ at an equilibrium $\delta^* \in \mathcal{C}(\pi/6)$ with $\pi/6 < \pi/2 - \psi_{\max}$: `Papers.arxiv_2212_09634.twoNodeAsymmetricNet_jacobianLaplacian_ne_symmetric_incMatrix_form` (`Papers/arxiv_2212_09634/Examples.lean`).

---

### 2. Proposition 2 (Appendix C): Symmetry at Spatially Homogeneous Equilibria

- **Source statement (`arXiv:2212.09634v1`, Appendix C, Proposition 2)**: States without qualification on $\delta^*$ that whenever $\delta^* \in \mathcal{C}(\gamma)$ is an equilibrium with $\gamma \in [0, \pi/2 - \psi_{\max})$, $\tilde{\mathcal{L}}(\delta^*)$ is a *non-symmetric* Laplacian matrix (arguing in the proof that $\tilde{\mathcal{L}}(\delta^*)^\top \ne \tilde{\mathcal{L}}(\delta^*)$ because $\hat{\mathbf{B}}^\top \ne \mathcal{B}^\top$).
- **Note**: In Eq. (16), the non-symmetric summand $\hat{\mathbf{B}}\,\mathrm{diag}(a_{ij}\sin\delta^*_{ij})\,\mathcal{B}^\top$ is weighted by $\sin(\delta^*_i - \delta^*_j)$. On any balanced lossy network (e.g., identical nodal ratios $(P_i^d - P_{L_i})$ matching $\sum_{j \in \mathcal{N}_i}(G_{ij} V_i^2 - a_{ij})$), $\delta^* = 0 \in \mathcal{C}(0)$ is a genuine equilibrium with $0 < \pi/2 - \psi_{\max}$ at which $\sin\delta^*_{ij} = 0$ on every edge, so $\tilde{\mathcal{L}}(\delta^*) = \mathcal{B}\,\mathrm{diag}(b_{ij})\,\mathcal{B}^\top$ is symmetric. Downstream spectral steps in the proof of frequency synchronization do not require non-symmetry — a symmetric connected Laplacian is an even simpler special case of the out-Laplacian Hurwitz analysis.
- **Formalization & counterexample**:
  - Exact symmetry characterizations: `Papers.arxiv_2212_09634.LossyKuramotoNetwork.jacobianLaplacian_isSymm_iff` and `Papers.arxiv_2212_09634.LossyKuramotoNetwork.jacobianLaplacian_not_isSymm_iff_of_mem_syncSet` (for $\delta^* \in \mathcal{C}(\gamma)$ with $\gamma < \pi/2 - \psi_{\max}$, $\tilde{\mathcal{L}}(\delta^*)$ is non-symmetric if and only if $\delta^*$ is non-constant).
  - Counterexample exhibiting an equilibrium $\delta^* \in \mathcal{C}(0)$ with symmetric $\tilde{\mathcal{L}}(\delta^*)$: `Papers.arxiv_2212_09634.exists_equilibrium_syncSet_isSymm_jacobianLaplacian` (`Papers/arxiv_2212_09634/Examples.lean`).

---

### 3. Appendix A and Appendix C: Sign of $\varpi_i$ in $H_i(\delta)$

- **Source statement (`arXiv:2212.09634v1`, Appendix A and Appendix C)**: Rewrites the oscillator dynamics in Eq. (2) as $\dot{\delta}_i = -k_{pi} H_i(\delta)$ where $H_i(\delta) := \varpi_i + \sum_{j \in \mathcal{N}_i}(b_{ij}\sin\delta_{ij} - a_{ij}\cos\delta_{ij})$.
- **Note**: Eq. (2) is $\dot{\delta}_i = k_{pi}\varpi_i - k_{pi}\sum_{j \in \mathcal{N}_i}(b_{ij}\sin\delta_{ij} - a_{ij}\cos\delta_{ij})$, so factoring out $-k_{pi}$ gives $H_i(\delta) = -\varpi_i + \sum_{j \in \mathcal{N}_i}(b_{ij}\sin\delta_{ij} - a_{ij}\cos\delta_{ij})$ (with $-\varpi_i$ rather than $+\varpi_i$). Because $\varpi_i$ is independent of $\delta$, both the shifted difference $\tilde{H}_i(\delta) - \tilde{H}_i(\delta^*)$ in Appendix A and the Jacobian $\tilde{\mathcal{L}}_{ij}(\delta^*) = \partial H_i / \partial \delta_j|_{\delta^*}$ are unaffected.
- **Formalization & counterexample**:
  - Repaired auxiliary field `LossyKuramotoNetwork.auxField` satisfying `rhs_eq_neg_gain_mul_auxField` (`Papers/arxiv_2212_09634/Defs.lean`).
  - Counterexample showing $+\varpi_i$ violates $\dot{\delta}_i = -k_{pi} H_i(\delta)$: `Papers.arxiv_2212_09634.exists_auxField_plus_naturalFreq_ne_neg_inv_gain_mul_rhs` (`Papers/arxiv_2212_09634/Examples.lean`).

---

### 4. Appendix B (Proof of Proposition 1): Non-Injectivity of $f(\delta)$ on $\mathcal{C}(\gamma)$

- **Source argument (`arXiv:2212.09634v1`, Appendix B)**: Deduces Proposition 1 by asserting that because $\sin(\cdot)$ and $\cos(\cdot)$ are real analytic, the right-hand side $f(\delta)$ of Eq. (2) is injective on $\mathcal{C}(\gamma)$ ("$f_i(\kappa^*_1) = f_i(\kappa^*_2)$ if and only if $\kappa^*_1 = \kappa^*_2$").
- **Note**: Real analyticity does not imply injectivity, and $f(\delta + c\mathbf{1}_N) = f(\delta)$ for every scalar shift $c \in \mathbb{R}$ while $\mathcal{B}^\top(\delta + c\mathbf{1}_N) = \mathcal{B}^\top \delta$. Thus distinct points $\delta_1 \ne \delta_2$ in $\mathcal{C}(\gamma) \cap [-\pi, \pi]^N$ satisfy $f(\delta_1) = f(\delta_2) = 0$. Nevertheless, the *statement* of Proposition 1 — uniqueness of the equilibrium phase differences $\delta^*_i - \delta^*_j$ across $\mathcal{C}(\gamma)$ for $\gamma \in [0, \pi/2 - \psi_{\max})$ — holds.
- **Formalization & counterexample**:
  - Non-injectivity witness on $\mathcal{C}(\gamma) \cap [-\pi, \pi]^2$: `Papers.arxiv_2212_09634.exists_distinct_mem_syncSet_rhs_eq` (`Papers/arxiv_2212_09634/Examples.lean`).
  - Complete proof of Proposition 1 via the fundamental theorem of calculus along the convex segment $(1-s)\delta_1 + s\delta_2 \in \mathcal{C}(\max(\gamma_1, \gamma_2))$, reducing $H(\delta_2) - H(\delta_1) = 0$ to the kernel of an integrated strongly connected out-Laplacian: `Papers.arxiv_2212_09634.LossyKuramotoNetwork.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet` and `incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet` (`Papers/arxiv_2212_09634/Synchronization.lean`).

---

### 5. Section II and Eq. (3): Torus Quotient vs. Unquotiented Interval $[-\pi, \pi]$

- **Source notation (`arXiv:2212.09634v1`, Section II and Eq. (3))**: Defines $\mathbb{T}^1 := [-\pi, \pi]$ in Section II (without quotienting $-\pi \sim \pi$ in the text) and writes $\mathcal{Y}_{\delta^*} = \{\delta^* + \delta_0 \mathbf{1}_N \mid \delta_0 \in \mathbb{T}^1\}$ in Eq. (3) while working in $\mathbb{R}^N$ coordinates in Appendix A.
- **Note**: In unquotiented Euclidean space $\mathbb{R}^N$, restricting $\delta_0$ to the closed interval $[-\pi, \pi]$ produces a compact line segment with boundary endpoints $\delta^* \pm \pi\mathbf{1}_N$; for any $\varepsilon > 0$, $\delta^* + (\pi + \varepsilon)\mathbf{1}_N$ is a stationary equilibrium at positive distance $\varepsilon$ from that segment, so local attraction to the unquotiented segment fails near its endpoints. Interpreting $\mathcal{Y}_{\delta^*}$ either as the full shift-invariant line $\{\delta^* + c\mathbf{1}_N \mid c \in \mathbb{R}\} \subseteq \mathbb{R}^N$ or modulo $2\pi$ on the compact phase torus $(\mathbb{R}/2\pi\mathbb{Z})^N$ (where shifts over $[-\pi, \pi]$ cover the entire closed circle) yields local asymptotic stability and exponential pointwise convergence.
- **Formalization & counterexample**:
  - Unquotiented segment counterexample: `Papers.arxiv_2212_09634.exists_not_attracted_to_compact_segment_syncManifold` (`Papers/arxiv_2212_09634/Examples.lean`).
  - Full shift-line stability in $V \to \mathbb{R}$ and `EuclideanSpace ℝ V`: `Papers.arxiv_2212_09634.LossyKuramotoNetwork.thrmfreq_frequency_synchronization`, `isLocallyAsymptoticallyStableSet_syncManifold`, and `isLocallyAsymptoticallyStableSet_euclideanSyncManifold` (`Papers/arxiv_2212_09634/Synchronization.lean`).
  - Compact quotient-torus parameterization over $[-\pi, \pi]$ and exponential attraction on `PhaseTorus V = V → AddCircle (2 * Real.pi)`: `Papers.arxiv_2212_09634.torusSyncManifold_eq_image_Icc`, `isCompact_torusSyncManifold`, and `LossyKuramotoNetwork.exists_nhd_torus_pointwiseExpConv_syncManifold` (`Papers/arxiv_2212_09634/Torus.lean`).

## Source & Attribution

- **Title**: *On the synchronization of the Kuramoto-type model of oscillators with lossy couplings*
- **Author(s)**: Yemi Ojo, Khaled Laib, Ioannis Lestas
- **Copyright**: Copyright © 2022 Yemi Ojo, Khaled Laib, Ioannis Lestas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09634 (`arXiv:2212.09634v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2212.09634v1`). Statement and proof discrepancies encountered during formalization are documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical results in `arXiv:2212.09634v1` are proved under standard Lean axioms:

1. **Graph setup, active-power droop model, and sine representation (`Papers/arxiv_2212_09634/Defs.lean`)**:
   - Canonical edge orientations `SimpleGraph.EdgeOrientation` of a finite connected undirected `SimpleGraph V`, signed incidence matrix `incMatrix` ($\mathcal{B}$), elementwise absolute incidence matrix `absIncMatrix` ($\hat{\mathbf{B}}$) identified with `SimpleGraph.incMatrix` (`absIncMatrix_apply_eq_simpleGraph_incMatrix`, `absIncMatrix_eq_submatrix_simpleGraph_incMatrix`), and characterization of $\ker(\mathcal{B}^\top)$ as constant vectors on connected graphs (`incMatrix_transpose_mulVec_eq_zero_iff`).
   - `LossyKuramotoNetwork V`: connected graph, positive symmetric conductances $G_{ij}$ and susceptances $B_{ij}$, positive nodal voltages $V_i$, power setpoints $P_i^d$, loads $P_{L_i}$, and droop gains $k_{pi}$, with derived lossy weights $a_{ij} = V_i V_j G_{ij}$, lossless weights $b_{ij} = V_i V_j B_{ij}$, effective natural frequencies $\varpi_i = P_i^d - P_{L_i} - \sum_{j \in \mathcal{N}_i} G_{ij} V_i^2$, and droop-control active-power equivalence (`droopControl_eq_rhs`, Remark 1).
   - Phase shifts $\psi_{ij} = \arctan(G_{ij}/B_{ij}) = \arctan(a_{ij}/b_{ij}) \in (0, \pi/2)$ (`phaseShift_eq_arctan_weights`, `phaseShift_pos`, `phaseShift_lt_pi_div_two`), monotonicity in $B_{ij}$ (`phaseShift_antitone_susceptance`, Remark 4), maximum phase shift $\psi_{\max}$ (`maxPhaseShift`), single-sine vector-field identity (`rhs_eq_sine_repr`, Lemma 1 / Remark 3), frequency synchronization (`IsFrequencySynchronized`, Definition 1), and synchronization set $\mathcal{C}(\gamma) = \{\delta \mid \|\mathcal{B}^\top \delta\|_\infty \le \gamma\}$ (`syncSet`, `mem_syncSet_iff_norm_incMatrix_transpose_mulVec_le`, Definition 2).
2. **Expanded Jacobian Laplacian (`Papers/arxiv_2212_09634/Laplacian.lean`)**:
   - Smoothness and exact Fréchet derivative of the nonlinear vector field (`contDiff_rhs`, `hasFDerivAt_auxField`, `hasFDerivAt_rhs`), identifying $\mathrm{D}f(\delta^*) = -\mathrm{diag}(k_p)\,\tilde{\mathcal{L}}(\delta^*)$ where $\tilde{\mathcal{L}}(\delta^*)$ is the directed out-Laplacian (`jacobianLaplacian_eq_outLaplacian`) of the state-dependent weight matrix $W_{ij}(\delta^*) = \sqrt{a_{ij}^2 + b_{ij}^2}\cos(\delta^*_i - \delta^*_j - \psi_{ij})$.
   - Expanded incidence decomposition $\tilde{\mathcal{L}}(\delta^*) = \mathcal{B}\,\mathrm{diag}(b_{ij}\cos\delta^*_{ij})\mathcal{B}^\top + \hat{\mathbf{B}}\,\mathrm{diag}(a_{ij}\sin\delta^*_{ij})\mathcal{B}^\top$ (`jacobianLaplacian_eq_expanded`, Proposition 2), zero row sums (`jacobianLaplacian_mulVec_one`), strict positivity of diagonal entries and negativity of off-diagonal edge entries on $\mathcal{C}(\gamma)$ (`jacobianLaplacian_diag_pos`, `jacobianLaplacian_offDiag_neg`), strong connectivity (`jacobianWeightMatrix_isStronglyConnected`), and exact symmetry characterization (`jacobianLaplacian_isSymm_iff`, `jacobianLaplacian_not_isSymm_iff_of_mem_syncSet`).
3. **Frequency synchronization and equilibrium phase-difference uniqueness (`Papers/arxiv_2212_09634/Synchronization.lean` and `Papers/arxiv_2212_09634/Torus.lean`)**:
   - **Theorem 1**: for any equilibrium $\delta^* \in \mathcal{C}(\gamma)$ with $\gamma < \pi/2 - \psi_{\max}$, the synchronization manifold $\mathcal{Y}_{\delta^*}$ is locally asymptotically stable and exponentially attracting (with global forward ODE trajectory existence) in the lifted space $V \to \mathbb{R}$ (`thrmfreq_frequency_synchronization`, `isLyapunovStableSet_syncManifold`, `isLocallyAsymptoticallyStableSet_syncManifold`, `hasLocalPointwiseAttractionToSet_syncManifold`, `exists_nhd_pointwiseExpConv_syncManifold`), in `EuclideanSpace ℝ V` under the Euclidean 2-norm (`isLocallyAsymptoticallyStableSet_euclideanSyncManifold`, `hasLocalPointwiseAttractionToSet_euclideanSyncManifold`), and on the compact quotient torus `PhaseTorus V = V → AddCircle (2 * Real.pi)` (`exists_nhd_torus_pointwiseExpConv_syncManifold`), with every point on $\mathcal{Y}_{\delta^*}$ individually Lyapunov stable (`lyapunovStable_of_mem_syncManifold` for canonical `ODE.IsLyapunovStable`).
   - **Proposition 1**: any two equilibria in $\mathcal{C}(\gamma_1)$ and $\mathcal{C}(\gamma_2)$ with $\gamma_1, \gamma_2 < \pi/2 - \psi_{\max}$ have identical pairwise phase differences $\delta_1(i) - \delta_1(j) = \delta_2(i) - \delta_2(j)$, identical oriented edge-difference vectors $\mathcal{B}^\top \delta_1 = \mathcal{B}^\top \delta_2$, and generate the same synchronization manifold (`phaseDiff_eq_of_rhs_eq_zero_mem_syncSet`, `incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet`, `mem_syncManifold_of_rhs_eq_zero_mem_syncSet`).
4. **Concrete networks and counterexamples (`Papers/arxiv_2212_09634/Examples.lean`)**:
   - Non-degenerate 2-node (`twoNodeSymmetricNet`, `twoNodeAsymmetricNet`) and non-complete, nonhomogeneous 3-node path-graph (`threeNodePathNet`) instances verifying joint satisfiability of Theorem 1 and Proposition 1 (`twoNodeAsymmetricNet_syncManifold_stable`, `threeNodePathNet_syncManifold_stable`), plus compiling counterexamples for the notes in `## Formalization Notes`.

Section IV of `arXiv:2212.09634v1` presents numerical time-domain plots for a randomly drawn 10-oscillator parameter sample and contains no mathematical propositions or theorems.

## Shared Mathematical Prerequisites

Two general, paper-independent modules in `PaperLib/` support the spectral and nonlinear ODE steps under standard Lean axioms:

- `PaperLib/Combinatorics/Digraph/LaplacianSpectrum.lean`: positive left Perron–Frobenius stationary vector and transverse Hurwitz stability of $-\mathrm{diag}(k)\,L_{\mathrm{out}}(W)$ on the stationary hyperplane for strongly connected nonnegative weight matrices.
- `PaperLib/Analysis/ODE/ShiftInvariantStability.lean`: finite-horizon Lyapunov set stability, global forward trajectory existence via compact trapping, and local asymptotic / pointwise exponential stability of 1-dimensional shift-invariant equilibrium lines $\{x^* + c v_0 \mid c \in \mathbb{R}\}$ in finite-dimensional normed spaces.
