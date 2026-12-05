# Multilevel-in-Layer Training for Deep Neural Network Regression (`arXiv:2211.06515v1`)

## Source & Attribution

- **Title**: *Multilevel-in-Layer Training for Deep Neural Network Regression*
- **Author(s)**: Colin Ponce, Ruipeng Li, Christina Mao, Panayot Vassilevski
- **Copyright**: Copyright © 2022 Colin Ponce, Ruipeng Li, Christina Mao, Panayot Vassilevski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06515 (`arXiv:2211.06515v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, operator identities, theorems, lemmas,
algorithms, and work-unit bounds in `arXiv:2211.06515v1` (`aa.tex`, Sections 2–8), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical scope covered**:
  - Abstract Full Approximation Scheme (FAS) for optimization (`fas.tex` Section 3 & `multigrid_background.tex` Section 2.1.1): nonlinear-to-linear residual reduction, Fréchet gradient of the $\tau$-corrected coarse objective, exact first-order gradient matching, exact quadratic optimality (`fas_theorem_quadratic`), first-order Taylor remainder cancellation (`fas_theorem_first_order`) and $C^2$ asymptotic optimality (`fas_theorem_isLittleO`) under $R H_g(x) P = H_{g_c}(\Pi x)$, coarse-space projection $Q^2 = Q$, orthogonal smoothing range characterization, and exact chain-rule/Lipschitz bounds for the Galerkin coarse functional $g_c(x_c) = g(P x_c)$.
  - Feedforward DNN parameter Hilbert spaces and transfer operators (`fas.tex` Sections 4–5.3): `DNNParams d` with bridges to `NeuralNetwork.AffineLayer` and `NeuralNetwork.ANNChain`, empirical-risk and minibatch identities, $C^n$ regularity of forward passes and objectives, nonlinear RAP restriction and coarse-to-fine prolongation recurrences, coordinate-sum proof of $R = P^T$, and $\Pi P = I$ / $Q^2 = Q$.
  - Neuron aggregation and greedy Heavy Edge Matching (`fas.tex` Sections 5.4–5.5): unweighted and row-norm-weighted aggregation matrices, ReLU / leaky-ReLU activation commutation conditions and opposite-sign sharpness counterexample, collinear invariance under $\tilde{P}_k \tilde{\pi}_k$, and full correctness invariants of `greedyHEM`.
  - Stochastic $\tau$-correction, multilevel FAS V-cycle, CNN extension, and work units (`fas.tex` Sections 5.6 & 6, `convolutional.tex` Section 7, `experiments.tex` Section 8, `darcy_experiments.tex` Section 8.2–8.3): partitioned-minibatch unbiasedness of `stochasticTau`, SGD with momentum, hierarchical learning-rate decay, stability-damped two-level and recursive multilevel V-cycles, Kronecker channel coarsening preserving 1D banded Toeplitz and 2D banded block-Toeplitz structure, and the closed-form $6s - 10s / 4^{k-1} < 6s$ V-cycle work-unit bound.
- **Empirical experiments note**: Sections 8.1–8.3 (`poisson_experiments.tex` and `darcy_experiments.tex`) report FEniCS/DOLFIN finite-element and PyTorch numerical benchmarks, loss curves, and tables; the mathematical hierarchical learning-rate schedule and V-cycle work-unit analysis from Section 8 are formalized in `VCycleAndConvolutional.lean`.

## Module Map

- [`Papers/arxiv-2211.06515.lean`](Papers/arxiv_2211_06515/): public umbrella module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2211_06515/Defs.lean): abstract two-level FAS operators, `LayerDims` and `DNNParams` Hilbert spaces, `evalDNN`, training objectives, `LayerTransferOps`, parameter transfer operators $(\Pi, P, R)$, and `stochasticTau`.
- [`OptimizationFAS.lean`](Papers/arxiv_2211_06515/OptimizationFAS.lean): FAS linear residual equivalence, coarse objective Fréchet calculus, quadratic and $C^2$ FAS optimality theorems, projection/smoothing orthogonality, Galerkin coarse functional calculus, and intended-domain witnesses.
- [`TransferOperators.lean`](Papers/arxiv_2211_06515/TransferOperators.lean): DNN objective identities, $C^n$ regularity, fine-to-coarse RAP restriction, coarse-to-fine prolongation, $R = P^T$ adjointness, $\Pi P = I$, $Q^2 = Q$, and multi-layer witness.
- [`AggregationAndHEM.lean`](Papers/arxiv_2211_06515/AggregationAndHEM.lean): unweighted and row-norm-weighted aggregation operators, ReLU/leaky-ReLU commutation and sharpness witness, and `greedyHEM` invariants.
- [`VCycleAndConvolutional.lean`](Papers/arxiv_2211_06515/VCycleAndConvolutional.lean): stochastic $\tau$-correction unbiasedness, SGD with momentum, stability-damped two-level and multilevel FAS V-cycles, 1D/2D convolutional channel coarsening, and V-cycle work-unit bounds.
- [Formalization Notes](#formalization-notes): compiled-source discrepancies and verified formal counterexamples.

## Formalization Notes

All notes below pertain strictly to the compiled source of
`arXiv:2211.06515v1` (`aa.tex` and its `\input`ted sections).

1. **Bias-component layer index in the restriction mapping** (`fas.tex`, Section 5.3,
   Equation `restriction mapping` at line 412, and proof of Lemma `lemma: R = transpose of P`
   at lines 427 and 431).
   - *Source discrepancy*: Equation `restriction mapping` writes
     $$\mathbf{R}\mathbf{x} = [(P_{k+1}^T W_k \pi_k^T),\; (P_k^T \mathbf{b}_k)],$$
     using $P_k^T$ rather than $P_{k+1}^T$ on the bias vector $\mathbf{b}_k$ (and line 427
     of the proof correspondingly writes $(P_k \mathbf{b}_k^c)_i$ instead of
     $(P_{k+1} \mathbf{b}_k^c)_i$ from Equation `interpolation mapping`). For general
     architectures with varying layer widths ($n_k \neq n_{k+1}$ and $n_k^c \neq n_{k+1}^c$),
     $P_k^T$ has shape $n_k^c \times n_k$ and cannot be applied to $\mathbf{b}_k \in
     \mathbb{R}^{n_{k+1}}$. Even when all layer widths are equal ($n_k = w$, $n_k^c = w_c$),
     setting the bias restriction to $P_k^T \mathbf{b}_k$ while prolongation uses $P_{k+1}
     \mathbf{b}_k^c$ violates the claimed adjoint identity $\mathbf{R} = \mathbf{P}^T$ whenever
     $P_k \neq P_{k+1}$.
   - *Formalization counterexample & repair*: `Papers.arxiv_2211_06515.exists_paperRawRestrictionMap_ne_adjoint`
     (in `Papers/arxiv-2211.06515/TransferOperators.lean`) exhibits a concrete constant-width
     two-layer network ($n_L = 1$, fine width $2$, coarse width $1$) satisfying $\pi_k P_k = I$
     on every layer for which the unshifted formula `paperRawRestrictionMap T` differs from
     `(prolongationMap T).adjoint`. `Papers.arxiv_2211_06515.restrictionMap` uses the matched
     index $(P_{k+1}^T \mathbf{b}_k)$, under which `restrictionMap_eq_adjoint_prolongationMap`
     establishes $\mathbf{R} = \mathbf{P}^T$ for arbitrary architectures.

2. **Coarse recurrence final-layer state index** (`fas.tex`, Section 5, Equation
   `coarse DNN recurrence` at line 306).
   - *Source discrepancy*: In the third line of Equation `coarse DNN recurrence`, the argument to
     $W_{n_L}^c$ is written as the fine hidden state $\mathbf{y}_{n_L}$ rather than the coarse
     hidden state $\mathbf{y}_{n_L}^c$ (which differs in dimension from the domain of $W_{n_L}^c$).
   - *Formalization repair*: The intended coarse recurrence is written accurately in Equation
     `restricted DNN recurrence` (line 367); `Papers.arxiv_2211_06515.evalDNN` on
     `DNNParams d_c` evaluates the coarse network on its own coarse state $\mathbf{y}_{n_L}^c$.

3. **V-cycle work-unit summation boundary exponent** (`experiments.tex`, Section 8, displayed
   work-unit equation at lines 8–9).
   - *Source discrepancy*: Line 8 writes the third summand ("tau correction work for next
     level") as $\sum_{i=0}^{k-3} (1/4)^i \cdot 2s + (1/4)^{k-1} \cdot s$, with exponent $k - 1$
     rather than $k - 2$ on the boundary term. Evaluating the printed sum yields
     $6s - 13s / 4^{k-1}$ for $k \ge 3$ (and $11/2$ at $k = 2, s = 2$) rather than the claimed
     closed form $6s - 10s / 4^{k-1}$ (line 9) or the prose two-level total of $7$ work units at
     $s = 2$ (line 5).
   - *Formalization counterexample & repair*: `Papers.arxiv_2211_06515.paperRawVCycleWorkUnits_eq_and_ne`
     (in `Papers/arxiv-2211.06515/VCycleAndConvolutional.lean`) proves that the literal expression
     `paperRawVCycleWorkUnits k s` evaluates to $6s - 13s / 4^{k-1} \neq 6s - 10s / 4^{k-1}$ for
     all $k \ge 3$ and $s \neq 0$. Replacing the boundary exponent in `vCycleTauNextWork` with
     $k - 2$ (matching the next coarser level's smoothing formula) yields
     `vCycleWorkUnits_eq_closed_form` ($6s - 10s / 4^{k-1}$ for all $k \ge 2$) and
     `vCycleWorkUnits_two_two` ($4.5 + 2.5 = 7$ at $k = 2, s = 2$).
