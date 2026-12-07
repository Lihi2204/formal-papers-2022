# Broadcasting Solutions on Networked Systems of Phase Oscillators (`arXiv:2209.05970v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč,
  and Lyle E. Muller
- **Title (`arXiv:2209.05970v2`)**: *Broadcasting solutions on networked systems of phase
  oscillators*
- **Source**: `arXiv:2209.05970v2` (`manuscript.tex`; published in
  *Chaos, Solitons & Fractals* 168 (2023), 113166, DOI: `10.1016/j.chaos.2023.113166`)

## Source & Attribution

- **Title**: *Broadcasting solutions on networked systems of phase oscillators*
- **Author(s)**: Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller
- **Copyright**: Copyright © 2022 Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05970 (`arXiv:2209.05970v2`); DOI: https://doi.org/10.1016/j.chaos.2023.113166; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

All declarations in this package reside strictly inside `namespace Papers.arxiv_2209_05970` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorems or conditional open-conjecture hypotheses.

The formalization covers all mathematical definitions, equations, propositions, remarks, and
analytical network models in Sections II–IV of `arXiv:2209.05970v2` (following the paper's v2
terminology of *networked systems / multi-level sub-networks (areas)* alongside the original module
names):

1. **Multi-level Kuramoto reduction and solution broadcasting (Section II)**:
   - Heterogeneous and homogeneous-frequency Kuramoto phase-oscillator vector fields, ODE solutions,
     and equilibria (`Papers.arxiv_2209_05970.kuramotoVecField`,
     `Papers.arxiv_2209_05970.homKuramotoVecField`, `Papers.arxiv_2209_05970.IsKuramotoSol`,
     `Papers.arxiv_2209_05970.IsHomKuramotoSol`,
     `Papers.arxiv_2209_05970.IsKuramotoEquilibrium`), including the intra-area and inter-area
     sum splitting of Equation (2.2).
   - Multi-level block assembly (`Papers.arxiv_2209_05970.multilayerMatrix`,
     `Papers.arxiv_2209_05970.fromSigmaBlocks`,
     `Papers.arxiv_2209_05970.IsEquitablePartition`) under row-regular off-diagonal inter-area
     blocks (`Papers.arxiv_2209_05970.IsRowRegularWith`) and arbitrary intra-area blocks,
     establishing that broadcasting a reduced $M$-node trajectory or equilibrium yields an exact
     multi-level trajectory or equilibrium on both uniform networks ($M \times N$ and flattened
     $\mathrm{Fin}\,(MN)$) and heterogeneous sub-network sizes ($\Sigma_l V_l$, Remark II.2).
     (Equitable-partition infrastructure is provided locally in
     `Papers/arxiv-2209.05970/BlockEquitable.lean` inside `namespace Papers.arxiv_2209_05970`
     because upstream `PaperLib.LinearAlgebra.Matrix.EquitablePartition` does not compile on this
     Lean `v4.36.0` base commit via its transitive dependency
     `PaperLib.Algebra.Polynomial.Parity`; similarly, `IsRowRegularWith` in
     `Papers/arxiv-2209.05970/Broadcast.lean` avoids importing
     `PaperLib.LinearAlgebra.TraceNorm.RegularBlock` (`Matrix.HasConstRowSum`), whose uncached
     upstream dependency `PaperLib.LinearAlgebra.TraceNorm.DaySo` fails to build in this
     environment with `Lean exited with code 137`.)
   - Coupling time-rescaling for nonzero coupling strengths (Proposition II.1,
     `Papers.arxiv_2209_05970.IsHomKuramotoSol.coupling_time_scale`) and preservation of the
     Kuramoto synchronization order parameter $R(t) = \bar{R}(t)$ across uniform-size areas
     (Proposition II.3, `Papers.arxiv_2209_05970.IsHomKuramotoSol.broadcastFinMul_orderParam`),
     together with synchronization ($R = 1$) and $p$-twisted state ($R = 0$ when $M \nmid p$)
     characterizations.
2. **Weighted graph Laplacians, joined Jacobians, and linear stability (Section III)**:
   - Spectral positivity and simple zero eigenvalue of the Laplacian $L_H = D_H - B_H$
     of an undirected connected weighted graph (Proposition III.1,
     `Papers.arxiv_2209_05970.IsUndirectedConnectedWeighted.existsUnique_eigenvalue_outLaplacian_eq_zero`,
     `Papers.arxiv_2209_05970.IsUndirectedConnectedWeighted.eigenvalue_outLaplacian_pos_of_ne_zero`).
   - Euclidean $L^2$ norm scaling $\sqrt{N}$ and subspace dimension $M < MN$ ($N \ge 2$) for
     broadcasted neighborhoods (`Papers.arxiv_2209_05970.broadcastEuclideanLinear`,
     `Papers.arxiv_2209_05970.norm_broadcastEuclideanLinear`,
     `Papers.arxiv_2209_05970.finrank_range_broadcastEuclideanLinear_lt`).
   - Genuine Fréchet derivative realization of the Kuramoto Jacobian
     (`Papers.arxiv_2209_05970.kuramotoJacobian`,
     `Papers.arxiv_2209_05970.hasFDerivAt_kuramotoVecField`,
     `Papers.arxiv_2209_05970.fderiv_homKuramotoVecField`), the block decomposition of the
     multi-level Jacobian at a broadcasted state, and the block row-sum quotient identity
     $\overline{J_A(\theta^\ast)} = J_{\bar{A}}(\bar{\theta}^\ast)$ (Proposition III.2,
     `Papers.arxiv_2209_05970.kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
     `Papers.arxiv_2209_05970.blockRowSum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`).
   - Exact complex-spectrum decomposition of $J_A(\theta^\ast)$ in terms of the shifted
     nonzero intra-area Laplacian spectra and $\mathrm{Spec}(J_{\bar{A}}(\bar{\theta}^\ast))$
     without inter-area symmetry assumptions (Proposition III.3,
     `Papers.arxiv_2209_05970.complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`).
   - Linear stability of broadcasted equilibria
     (`Papers.arxiv_2209_05970.IsLinearlyStableKuramotoEquilibrium`): unconditional
     multi-level-to-reduced stability implication, full equivalence under symmetric inter-area
     couplings $\varepsilon_{lk} = \varepsilon_{kl}$, general necessary and sufficient criterion
     for directed inter-area couplings, and positive-weight directed counterexamples showing why
     symmetry is needed in the forward direction (see [Formalization Notes](#formalization-notes)).
3. **Analytical network benchmarks, twisted states, and perturbation bounds (Section IV)**:
   - **Section IV.A (Figure 2a–e)**: Phase synchronization ($R = \bar{R} = 1$) and linear stability
     of uniform-phase equilibria for arbitrary connected undirected intra-area topologies and
     symmetric positive-off-diagonal inter-area couplings on $M = 3, N = 100$ networks, including
     both uniform circulant-ring benchmarks (`circulantRingAdj 100 10`) and distinct unweighted
     $0/1$ connected intra-area topologies with heterogeneous symmetric inter-area weights
     $\varepsilon_{lk} \in [0.005, 0.01]$
     (`Papers.arxiv_2209_05970.three_layer_synchronization_of_symm_allToAll`,
     `Papers.arxiv_2209_05970.exists_three_layer_v2_synchronization_witness`). Also proves the
     analytical intra-area perturbation bound $|R(\theta^\ast + \delta) - \bar{R}(\bar{\theta}^\ast)|
     \le \eta$ for pointwise phase perturbations $|\delta_k| \le \eta$ and exhibits large
     perturbations ($\eta = \pi$) that break order-parameter synchronization from $R = 1$ to $0$,
     corresponding to Figure 2(e)
     (`Papers.arxiv_2209_05970.abs_kuramotoOrderParam_broadcastFinMul_add_sub_le`,
     `Papers.arxiv_2209_05970.exists_large_perturbation_orderParam_ne`).
   - **Section IV.B (Figure 3)**: Equilibrium, zero order parameter ($R = \bar{R} = 0$), explicit
     positive Jacobian eigenvalue $\frac{3}{2} N \varepsilon$ ($3/2$ at $\varepsilon = 0.01$, $N =
     100$), and linear instability of the $p = 1$ twisted state and its broadcast on $M = 3$
     all-to-all coupled areas (`Papers.arxiv_2209_05970.unstable_twistedState_three_layer_v2_benchmark`,
     `Papers.arxiv_2209_05970.exists_three_layer_v2_unstable_twistedState_witness`).
   - **Section IV.C (Figure 4)**: Coupling time-rescaling and phase synchronization on $M = 50,
     N = 100$ all-to-all networks with both uniform ($\varepsilon_{\text{val}} \in [0.001, 0.005]$)
     and heterogeneous symmetric positive-off-diagonal inter-area couplings
     (`Papers.arxiv_2209_05970.fifty_layer_synchronization_of_symm`,
     `Papers.arxiv_2209_05970.exists_fifty_layer_allToAllAdj_synchronization_witness`,
     `Papers.arxiv_2209_05970.exists_fifty_layer_v2_heterogeneous_witness`), together with
     linear stability of the $p = 1$ twisted state ($R = \bar{R} = 0$) and its broadcast on
     $M$-area degree-$2$ nearest-neighbor rings (`Papers.arxiv_2209_05970.cycleGraphAdj M`) for
     all $M \ge 5$ (including $M = 50, N = 100$).

Empirical time-series plots from random initial conditions in Figures 2–4 are represented by their
analytical ODE reduction, order-parameter invariance and perturbation bounds, coupling time-scaling,
and linear stability/instability theorems rather than numerical ODE integration traces.

## Formalization Notes

### Symmetry of Inter-Area Couplings in the Concluding Linear-Stability Proposition of Section III

- **Source location**: `manuscript.tex` (`arXiv:2209.05970v2`),
  Section III (Stability of equilibrium points), standing assumptions (1)–(2) at lines 356–359 and
  the concluding unlabelled proposition and proof at lines 510–523 (proof at line 515, immediately
  following Proposition III.3).
- **Summary of discrepancy**: Lines 356–359 assume that each intra-area block $A_{ll}$ is the
  adjacency matrix of an undirected, connected, weighted graph with positive weights, and that each
  off-diagonal inter-area block satisfies $A_{lk} = \varepsilon_{lk} \mathbf{1}_N$ ($l \ne k$),
  without requiring inter-area symmetry $\varepsilon_{lk} = \varepsilon_{kl}$ (and both
  Proposition III.2 and Proposition III.3 hold without symmetry). The concluding proposition at
  lines 510–512 states unconditionally that a fixed point $\bar{\theta}^\ast$ of the reduced system
  is linearly stable if and only if its broadcast $\theta^\ast$ is linearly stable; the proof of the
  forward direction (line 515) treats $J_{\bar{A}}(\bar{\theta}^\ast)$ as symmetric
  negative-semidefinite to deduce $\lambda_i \ge 0$ via Sylvester's criterion. When
  $\varepsilon_{lk} \ne \varepsilon_{kl}$, $J_{\bar{A}}(\bar{\theta}^\ast)$ need not be symmetric:
  a linearly stable reduced equilibrium can have $\lambda_l < 0$ on a sub-network $l$, so that an
  intra-area Laplacian eigenvalue $0 < \mu < -\lambda_l$ produces a strictly positive full-system
  Jacobian eigenvalue $-\mu - \lambda_l > 0$ by Proposition III.3.
- **Verified counterexamples under all standing assumptions** (proved under standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound`, with phases in $[-\pi, \pi]$, identical natural
  frequencies across all oscillators, loopless undirected connected positively weighted intra-area
  graphs, and strictly positive off-diagonal couplings $\varepsilon_{lk} > 0$):
  1. `Papers.arxiv_2209_05970.exists_zero_freq_directed_positive_broadcast_not_stable`
     (`Papers/arxiv-2209.05970/Simulations.lean`, built on
     `Papers.arxiv_2209_05970.directedWitnessPhase` and
     `Papers.arxiv_2209_05970.directedWitnessJacobian` in
     `Papers/arxiv-2209.05970/Networks.lean`): $M = 5$ areas of $N = 2$ oscillators, common
     frequency $\omega = 0$, unweighted connected $K_2$ intra-area graphs (`cycleGraphAdj 2`,
     nonzero Laplacian eigenvalue $\mu = 2$), phases $\bar{\theta}^\ast \in [-\pi, \pi]^5$, and
     strictly positive off-diagonal couplings $\varepsilon_{lk} > 0$. The reduced Jacobian has
     characteristic polynomial
     $X (X^4 + 83183 X^3 + 819304763 X^2 + 9144799504392 X + 55150281385945872)$, which is
     transversely stable by the Routh–Hurwitz criterion, while $\lambda_0 = -5029 < 0$ yields the
     positive full-system eigenvalue $-2 - (-5029) = 5027 > 0$.
  2. `Papers.arxiv_2209_05970.exists_pos_asymmetric_meanField_reduced_stable_broadcast_unstable`
     (`Papers/arxiv-2209.05970/StabilityWitness.lean`): $M = 5$ areas of $N = 3$ oscillators,
     common frequency $\omega = 24/25$, loopless positively weighted $3$-cycle intra-area graphs
     $\frac{1}{4} C_3$ ($\mu = 3/4$), phases in $(-\pi, \pi]$, and strictly positive
     $\varepsilon_{lk} > 0$, where all four nonzero reduced eigenvalues are distinct negative real
     numbers, yet $\lambda_0 = -23681/21450 < 0$ produces the positive full-system eigenvalue
     $-3/4 - \lambda_0 = 15187/42900 > 0$.
- **Sharp repaired statements formalized in `Papers/arxiv-2209.05970/Stability.lean`**:
  - Unconditional reverse implication (no symmetry on $\varepsilon$):
    `Papers.arxiv_2209_05970.IsLinearlyStableKuramotoEquilibrium.of_broadcastProd_meanField` and
    `Papers.arxiv_2209_05970.IsLinearlyStableKuramotoEquilibrium.of_broadcastFinMul_meanField`.
  - Full equivalence under symmetric inter-area couplings ($\varepsilon_{lk} = \varepsilon_{kl}$):
    `Papers.arxiv_2209_05970.isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm`,
    `Papers.arxiv_2209_05970.isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_symm`,
    and their flattened `Fin (M * N)` counterparts.
  - Exact necessary and sufficient criterion for arbitrary directed inter-area couplings:
    `Papers.arxiv_2209_05970.isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff`
    and
    `Papers.arxiv_2209_05970.isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff`
    (reduced linear stability together with $0 < \mathrm{Re}(z) + \lambda_l$ for every area $l$
    and every nonzero $z \in \mathrm{Spec}(L_{A_{ll}})$).

## Module Structure

| Module | Paper Section(s) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv-2209.05970/BlockEquitable.lean` | Preliminaries for Sections II–III | Self-contained block assembly `fromSigmaBlocks`, `IsEquitablePartition`, invariant block-constant/zero-sum subspaces, complementary charpoly factorization, and $\mathrm{Fin}\,3$ complete-graph eigenvalue identity (replaces upstream `PaperLib.LinearAlgebra.Matrix.EquitablePartition`, which does not compile on this `v4.36.0` base commit via `PaperLib.Algebra.Polynomial.Parity`). |
| `Papers/arxiv-2209.05970/Broadcast.lean` | Section II (Kuramoto oscillators on a network of networks), Section IV Eq. (4.1) | Kuramoto ODEs, row-regular multi-level reduction, uniform and heterogeneous broadcasting, Proposition II.1 (time-scaling), Remark II.2, Proposition II.3 (order parameter), and twisted-state coherence. |
| `Papers/arxiv-2209.05970/Laplacian.lean` | Section III (Propositions III.1 and III.3) | Complex matrix spectrum, transverse linear stability, undirected connected weighted graph Laplacians, and joined Laplacian-shifted block-matrix charpoly/spectrum/stability decompositions. |
| `Papers/arxiv-2209.05970/Stability.lean` | Section III (Stability of equilibrium points) | Genuine Fréchet derivative Kuramoto Jacobian, Euclidean $L^2$ neighborhood broadcasting, Proposition III.2 (block Jacobian & block row-sum quotient), Proposition III.3 (spectrum union), and linear stability theorems. |
| `Papers/arxiv-2209.05970/StabilityWitness.lean` | Section III (Stability of equilibrium points) | Intended-domain $3 \times 3$ symmetric linear-stability witness and $5 \times 3$ all-positive asymmetric counterexample with four distinct negative real reduced eigenvalues. |
| `Papers/arxiv-2209.05970/Networks.lean` | Sections III & IV | All-to-all, circulant $K$-nearest-neighbor ring, and degree-$2$ cycle graphs, ring twisted-state equilibria and Laplacian Jacobians, quartic Routh–Hurwitz criterion, and rational-trigonometric `Fin 5` directed witness. |
| `Papers/arxiv-2209.05970/Simulations.lean` | Sections III & IV (Numerical simulations and examples) | Zero-frequency unweighted-$K_2$ $5 \times 2$ directed counterexample, Section IV.A synchronization ($M = 3, N = 100, K = 10$), Section IV.B unstable $3$-area twisted state, and Section IV.C $50$-area scaling and stable ring twisted states ($M \ge 5$, $M = 50, N = 100$). |
| `Papers/arxiv-2209.05970/SimulationsV2.lean` | Section IV (Numerical simulations and examples, `arXiv:2209.05970v2`) | Heterogeneous symmetric inter-area synchronization benchmarks for $M = 3, N = 100$ (distinct `0/1` graphs, $\varepsilon_{lk} \in [0.005, 0.01]$) and $M = 50, N = 100$ ($\varepsilon_{lk} \in [0.001, 0.005]$), analytical Figure 2(e) order-parameter perturbation bound and large-perturbation breakdown, and explicit eigenvalue-$3/2$ Section IV.B unstable twisted-state witness. |
| `Papers/arxiv-2209.05970.lean` | All sections | Umbrella module re-exporting all submodules. |
