# Formalization of *"Mitigating spectral bias for the multiscale operator learning"* (`arXiv:2210.10890v1`)

## Formalization Notes

The notes below record two minor mathematical and notational discrepancies identified while formalizing Xinliang Liu, Bo Xu, Shuhao Cao, and Lei Zhang, *"Mitigating spectral bias for the multiscale operator learning"* (`arXiv:2210.10890v1`, compiled source `v2_jcp.tex`), together with compiling Lean 4 counterexamples on genuine mathematical carriers and the amended formulations proved in `Papers/arxiv_2210_10890/`.

---

### 1. Missing Complex Modulus in the Discrete $H^1$ Seminorm

- **Source location**: `arXiv:2210.10890v1` (`v2_jcp.tex`), Section 3.2 (*Training Setup — Empirical $H^1$ Loss Function*), line 782 (immediately following Equation `(9)`, line 780).
- **Statement in source**: On the $n \times n$ uniform 2D grid $\mathsf{G}^2 = \{(x_1, x_2) = (ih, jh) \mid i, j = 0, \dots, n-1\}$ with normalized discrete Fourier transform
  $$\mathcal{F}(f)(\xi) := \frac{1}{\sqrt{n}} \sum_{x \in \mathsf{G}^2} f(x) e^{-2 i \pi x \cdot \xi}, \qquad \xi \in \mathbb{Z}_n^2 := \left\{\xi = (\xi_1, \xi_2) \in \mathbb{Z}^2 \;\middle|\; -n/2 + 1 \le \xi_j \le n/2,\; j = 1, 2\right\}$$
  (`v2_jcp.tex`, Equation `(8)`, line 774), line 782 writes
  $$\|\mathbf{u}\|_{h} := \sqrt{\sum_{\xi \in \mathbb{Z}_n^2} |\xi|^2 (\mathcal{F}(\mathbf{u})(\xi))^2}.$$
- **Note**: The formula squares the complex Fourier coefficient $\mathcal{F}(\mathbf{u})(\xi) \in \mathbb{C}$ directly rather than taking its squared complex modulus $|\mathcal{F}(\mathbf{u})(\xi)|^2$. Even for real-valued grid functions $\mathbf{u} : \mathsf{G}^2 \to \mathbb{R}$, the DFT coefficients $\mathcal{F}(\mathbf{u})(\xi)$ are complex-valued in general (purely imaginary whenever $\mathbf{u}$ is antisymmetric under $x \mapsto -x \bmod n$). Consequently, $(\mathcal{F}(\mathbf{u})(\xi))^2$ can be strictly negative real (and for even $n$, where $\xi_j = n/2$ has no distinct partner $-n/2 \in \mathbb{Z}_n$, the sum is not even guaranteed to be real-valued), so the sum inside the square root fails to be nonnegative and does not define a real seminorm.
- **Lean counterexample**: In [`Papers/arxiv_2210_10890/SpectralLoss.lean`](Papers/arxiv_2210_10890/SpectralLoss.lean), `rawPaperDiscreteH1Sq` formalizes the literal un-modded sum $\sum_{\xi} |\xi|^2 (\mathcal{F}(u)(\xi))^2$. For $n = 4$ and the real-valued grid function `counterexampleGridFn` given by $u(i/4, j/4) = \sin(\pi i / 2)$ (`counterexampleGridFn_eq_sin`), the nonzero DFT modes are $\xi = (1, 0)$ (with $\mathcal{F}(u)(1, 0) = -4i$ and $|\xi|^2 = 1$) and $\xi = (3, 0) \equiv (-1, 0) \pmod 4$ (with $\mathcal{F}(u)(3, 0) = 4i$ and $|\xi|^2 = 1$). Theorem `rawPaperDiscreteH1Sq_counterexample` proves
  $$\mathrm{rawPaperDiscreteH1Sq}\;4\;u = (-4i)^2 + (4i)^2 = -32 \in \mathbb{C},$$
  and `rawPaperDiscreteH1Sq_counterexample_re_lt_zero` proves that its real part is strictly negative (`-32 < 0`).
- **Formalized statement**: Replacing $(\mathcal{F}(\mathbf{u})(\xi))^2$ by the squared complex modulus $\|\mathcal{F}(\mathbf{u})(\xi)\|^2$ yields `discreteH1SeminormSq` and `discreteH1Seminorm` in [`Papers/arxiv_2210_10890/SpectralLoss.lean`](Papers/arxiv_2210_10890/SpectralLoss.lean):
  $$\|\mathbf{u}\|_{h} := \sqrt{\sum_{\xi \in \mathbb{Z}_n^2} |\xi|^2 \|\mathcal{F}(\mathbf{u})(\xi)\|^2}.$$
  On the same counterexample `counterexampleGridFn`, `discreteH1SeminormSq_counterexample` proves `discreteH1SeminormSq 4 counterexampleGridFn = 32` (`discreteH1Seminorm_counterexample_pos`). Moreover, `discreteH1Seminorm` satisfies nonnegativity (`discreteH1Seminorm_nonneg`), absolute homogeneity (`discreteH1Seminorm_smul`), the triangle inequality (`discreteH1Seminorm_add_le`), and exact vanishing on spatially constant grid functions for all $n > 0$ (`discreteH1Seminorm_eq_zero_iff_const`).
  *(Note on 2D DFT normalization)*: On the 2D grid $\mathsf{G}^2$ of cardinality $n^2$, the $1/\sqrt{n}$ prefactor in Equation `(8)` scales the 2D Parseval identity by a factor of $n$ (`sum_norm_sq_dft2D`), whereas the $1/n$ normalization (`dft2DUnitary`) is an exact $L^2(\mathsf{G}^2)$ isometry (`sum_norm_sq_dft2DUnitary`); because `empiricalH1Loss` (`\mathcal{L}^H`) is a ratio of two $\|\cdot\|_h$ seminorms, `empiricalH1Loss_unitary_eq` proves that both normalizations yield the exact same relative $H^1$ loss.

---

### 2. Shifted Channel-Dimension Indices on Reduce Matrices $\mathbf{R}_s^{(m)}$

- **Source location**: `arXiv:2210.10890v1` (`v2_jcp.tex`), Section 2.3.1 (*Reduce Operation using the quadtree hierarchy*), line 395, and Section 2.3.4 (*Hierarchical Matrix Perspective — STEP 1*), line 510.
- **Statement in source**: For level $m = r - 1, \dots, 1$, the reduce operation aggregates $(m+1)$-th level child tokens $\mathbf{q}_{(i,s)}^{(m+1)} \in \mathbb{R}^{\mathcal{C}^{(m+1)}}$ into the $m$-th level parent token $\mathbf{q}_i^{(m)} \in \mathbb{R}^{\mathcal{C}^{(m)}}$ via
  $$\mathbf{q}_i^{(m)} = \sum_{s} \mathbf{R}_s^{(m)} \mathbf{q}_{(i,s)}^{(m+1)}$$
  (and in stacked matrix form on lines 482–509, $\widetilde{\mathbf{R}}^{(m)}$ multiplies the level-$(m+1)$ token vector on the right to produce the level-$m$ token vector). However, lines 395 and 510 write $\mathbf{R}_s^{(m)} \in \mathbb{R}^{\mathcal{C}^{(m-1)} \times \mathcal{C}^{(m)}}$ instead of $\mathbb{R}^{\mathcal{C}^{(m)} \times \mathcal{C}^{(m+1)}}$ (by contrast, the decompose matrices $\mathbf{D}_s^{(m)}$ acting between the same levels $m$ and $m+1$ are correctly written as $\mathbf{D}_s^{(m)} \in \mathbb{R}^{\mathcal{C}^{(m)} \times \mathcal{C}^{(m+1)}}$ on line 413).
- **Note**: Whenever the channel dimension $\mathcal{C}^{(m)}$ varies across levels—as in Section 2.4 (`v2_jcp.tex`, lines 643–649), where a three-level hierarchy uses $\mathcal{C}^{(1)} = 4C$, $\mathcal{C}^{(2)} = 2C$, $\mathcal{C}^{(3)} = C$—a matrix in $\mathbb{R}^{\mathcal{C}^{(m-1)} \times \mathcal{C}^{(m)}}$ neither matches the column dimension $\mathcal{C}^{(m+1)}$ of $\mathbf{q}_{(i,s)}^{(m+1)}$ nor produces an output of row dimension $\mathcal{C}^{(m)}$ (and at the coarsest transition $m = 1$, $\mathcal{C}^{(0)}$ is not defined).
- **Lean counterexample**: In [`Papers/arxiv_2210_10890/Attention.lean`](Papers/arxiv_2210_10890/Attention.lean), theorem `paperVaryingChannelConfig_dim_mismatch` instantiates the paper's three-level varying-channel configuration `paperVaryingChannelConfig C` ($\mathcal{C}^{(1)} = 4C, \mathcal{C}^{(2)} = 2C, \mathcal{C}^{(3)} = C$) for any $C > 0$ and proves that at the level-$2 \leftarrow 3$ transition (`t = 1`), the conformable dimensions $(\mathcal{C}^{(2)}, \mathcal{C}^{(3)}) = (2C, C)$ are strictly unequal to the shifted pair $(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = (4C, 2C)$.
- **Formalized statement**: In `HanoWeights` ([`Papers/arxiv_2210_10890/Defs.lean`](Papers/arxiv_2210_10890/Defs.lean)), the reduce matrices `reduceQ`, `reduceK`, and `reduceV` at transition index `t : Fin cfg.depthPred` (representing level $m = t + 1 \in \{1, \dots, r-1\}$) have type
  $$\mathrm{Matrix}\;(\mathrm{Fin}\;(\mathrm{cfg.channels}\;t.\mathrm{castSucc}))\;(\mathrm{Fin}\;(\mathrm{cfg.channels}\;t.\mathrm{succ}))\;\mathbb{R} \cong \mathbb{R}^{\mathcal{C}^{(m)} \times \mathcal{C}^{(m+1)}},$$
  matching `HanoWeights.decompose` and making all matrix-vector products in `reduceLevel`, `reduceMatrix`, `downTransfer`, and `vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec` dimensionally conformable for arbitrary levelwise channel schedules.

## Source & Attribution

- **Title**: *Mitigating spectral bias for the multiscale operator learning*
- **Author(s)**: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang
- **Copyright**: Copyright © 2022 Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10890 (`arXiv:2210.10890v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory contains a Lean 4 formalization of the mathematical definitions, neural-operator architecture, $\mathscr{H}^2$-matrix decomposition, computational complexity theorem, PDE benchmark formulations, and spectral loss functionals in `arXiv:2210.10890v1` (compiled LaTeX source `v2_jcp.tex`, 1,453 lines through `\end{document}`).

- **Formalized mathematical content**:
  - **Operator learning setup** (Section 2.1): expected risk functional $\mathbb{E}_{a \sim \mu}[\mathcal{L}(\mathcal{N}(a, \theta), \mathcal{S}(a))]$ and optimal parameter predicate $\theta^* \in \arg\min_{\theta \in \Theta}$.
  - **Hierarchical tree discretization & 2D quadtree geometry** (Sections 2.1.1, 2.3.1, 2.3.2, 2.3.4, 2.4): $b$-ary tree index sets $\mathcal{I}^{(m)} = \{0, \dots, b-1\}^m$, child and descendant partitions with exact cardinalities $b^{k-m}$, the 2D Morton / quadtree spatial bijection $\mathcal{I}^{(m)} \simeq \{0, \dots, 2^m - 1\}^2$ characterizing descendant clusters as dyadic sub-squares, and symmetric $(2r_{\mathrm{win}}+1)^2$ local attention windows ($\le 9$ tokens for the paper's $3 \times 3$ windows).
  - **Vanilla attention & HANO V-cycle architecture** (Sections 2.2–2.4, Algorithm 1): scaled dot-product attention $\mathcal{G}(\mathbf{q}_i, \mathbf{k}_j) = \exp(\mathbf{q}_i \cdot \mathbf{k}_j / \sqrt{\mathcal{C}})$, row-stochastic softmax normalization, equivalence to `NeuralNetwork.scaledDotProductAttention`, the three-stage V-cycle (reduce, multilevel local attention, decompose & mix), and multi-cycle iteration with `NeuralNetwork.layerNorm`.
  - **$\mathscr{H}^2$-matrix decomposition & off-diagonal cluster rank bounds** (Section 2.3.4, Equations `(5)`–`(6)`, Figure 5): explicit block-bidiagonal transfer matrices $\widetilde{\mathbf{R}}^{(m)}, \widetilde{\mathbf{D}}^{(m)}$, multilevel local attention matrices $\mathbf{G}_{\mathrm{loc}}^{(m)}$, exact equivalence of Algorithm 1 to multiplication by the hierarchical attention matrix $\mathbf{G}_h$, off-neighborhood block vanishing, and exact cluster submatrix rank bounds $\mathrm{rank} \le \mathcal{C}^{(m)}$.
  - **Linear $\mathcal{O}(N)$ computational complexity** (Section 2.3.5, Proposition 2.1): exact flop count across levels and proof that one HANO V-cycle on a quadtree hierarchy has cost $\le 2(c C_{\max} + 2 C_{\max}^2) N$ in the finest-level token count $N = |\mathcal{I}^{(r)}| = 4^r$.
  - **Multiscale PDE benchmarks** (Sections 3.1, 3.4, 3.5): weak-solution existence, uniqueness, energy stability, and continuous coefficient dependence in $H_0^1(\Omega)$ (via Lax–Milgram) for the divergence-form elliptic PDE $-\nabla \cdot (a \nabla u) = f$ with two-phase (*Darcy smooth* / *Darcy rough*) and six-scale trigonometric product coefficients; incompressibility $\nabla \cdot (\nabla^\perp \psi) = 0$ and the vorticity–streamfunction 2D Navier–Stokes equations (with an explicit Taylor–Green solution witness); and the heterogeneous acoustic Helmholtz boundary-value problem with wave speed $c(x) = 20 + \tanh(\tilde{c}(x)) \in (19, 21)$ (with an explicit plane-wave solution witness).
  - **Normalized 2D DFT & empirical $H^1$ loss** (Sections 3.2–3.3, Equations `(8)`–`(9)`): 2D discrete Fourier inversion and Parseval identities, the repaired discrete $H^1$ seminorm $\|\mathbf{u}\|_h$ (seminorm axioms and constant-function kernel characterization, paired with a compiling $4 \times 4$ counterexample to the un-modded formula in `v2_jcp.tex` line 782), empirical $L^2$ and $H^1$ losses $\mathcal{L}^L, \mathcal{L}^H$, and frequency-wise error $\mathcal{E}(\mathcal{N}; \xi)$.
- **Out-of-scope empirical content**: Neural-network training runs, GPU memory/runtime measurements, and numerical accuracy tables in Sections 3–4 are empirical computational benchmarks rather than mathematical theorems and are not formalized.

---

## Module Guide & Source Mapping

| Module | Paper Section(s) (`v2_jcp.tex`) | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2210_10890/Defs.lean) | §2.1 (lines 265–270), §2.1.1 (lines 287–298), §2.3.1–2.4 (lines 386–430, 636–675) | `expectedRisk`, `IsOptimalParam`, `TreeIndex`, `childIndex`, `parentIndex`, `childSet`, `ancestorAt`, `descendantSet`, `HierarchyConfig`, `HanoWeights`, `paperVaryingChannelConfig`, `uniformAveragingWeights` |
| [`Hierarchy.lean`](Papers/arxiv_2210_10890/Hierarchy.lean) | §2.1.1 (Figure 2), §2.3.1–2.3.2 (lines 386–406), §2.3.4 (lines 600–614), §2.4 (Table 1) | `childIndexEquiv`, `pairwiseDisjoint_childSet`, `biUnion_childSet`, `pairwiseDisjoint_descendantSet`, `biUnion_descendantSet`, `card_descendantSet`, `quadtreeToGrid2D`, `quadtreeToGrid2D_descendantSet`, `gridWindowNeighbors`, `quadtreeWindowNeighbors`, `card_quadtreeWindowBall_three_le`, `paperQuadtreeConfig`, `paperDefaultHanoConfig` |
| [`MultiscalePDE.lean`](Papers/arxiv_2210_10890/MultiscalePDE.lean) | §3.1 (lines 702–735, Eq. `(7)`), §3.4 (lines 1056–1068), §3.5 (lines 1127–1139) | `IsEllipticCoeff`, `existsUnique_darcyWeakSolution`, `darcySolutionOp`, `norm_darcySolutionOp_le`, `norm_darcySolutionOp_sub_le`, `twoPhaseCoeff`, `isEllipticCoeff_darcySmooth`, `isEllipticCoeff_darcyRough`, `multiscaleTrigCoeff`, `contDiff_multiscaleTrigCoeff`, `existsUnique_darcyWeakSolution_multiscaleTrig`, `perpGrad`, `div_perpGrad_eq_zero`, `IsVorticityStreamfunctionSolution`, `isVorticityStreamfunctionSolution_taylorGreen`, `helmholtzWaveSpeed`, `helmholtzWaveSpeed_bounds`, `IsHelmholtzSolution`, `isHelmholtzSolution_const_waveSpeed` |
| [`Attention.lean`](Papers/arxiv_2210_10890/Attention.lean) | §2.2 (lines 300–316, Eqs. `(1)`–`(3)`), §2.3.1–2.3.5 (lines 386–630, Alg. 1, Eqs. `(4)`–`(6)`, Fig. 5, Prop. 2.1), §2.4 | `scaledDotPotential`, `softmaxWeight`, `vanillaAttention`, `vanillaAttention_eq_scaledDotProductAttention`, `reduceLevel`, `localAttentionLevel`, `decomposeMixAllLevels`, `vCycleFromQKV`, `vCycleOutput`, `iteratedVCycle`, `iteratedVCycleLayerNorm`, `reduceMatrix`, `decomposeMatrix`, `localAttnMatrix`, `hierarchicalAttnMatrix`, `vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec`, `vCycleOutput_eq_hierarchicalAttnMatrix_mulVec`, `levelClusterSubmatrix_eq_zero_of_not_neighbor`, `levelClusterSubmatrix_rank_le`, `levelChannelSliceSubmatrix_rank_le`, `vCycleFlops`, `vCycleFlops_quadtree_linear_bound`, `vCycleFlops_paperDefaultHanoConfig_bound`, `paperVaryingChannelConfig_dim_mismatch` |
| [`SpectralLoss.lean`](Papers/arxiv_2210_10890/SpectralLoss.lean) | §3.2 (lines 748–783, Eqs. `(8)`–`(9)`), §3.3 (lines 943–946) | `Grid2D`, `FreqGrid2D`, `centeredFreq`, `freqSqNorm`, `image_centeredFreq_eq_Icc`, `dft2D`, `dft2DUnitary`, `sum_norm_sq_dft2D`, `sum_norm_sq_dft2DUnitary`, `dft2D_inversion`, `rawPaperDiscreteH1Sq`, `counterexampleGridFn`, `rawPaperDiscreteH1Sq_counterexample`, `discreteH1Seminorm`, `discreteH1Seminorm_smul`, `discreteH1Seminorm_add_le`, `discreteH1Seminorm_eq_zero_iff_const`, `empiricalL2Loss`, `empiricalH1Loss`, `empiricalH1Loss_unitary_eq`, `freqError` |
| [`../arxiv-2210.10890.lean`](Papers/arxiv_2210_10890/) | Umbrella export | Re-exports all five modules above |

---
