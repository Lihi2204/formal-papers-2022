# Efficient-Adam: Communication-Efficient Distributed Adam (`arXiv:2205.14473v1`)

Lean 4 formalization of the algorithm, quantization and compression frameworks, error-feedback recursion bounds, virtual-iterate descent analysis, and nonconvex convergence and complexity theorems of Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`), together with machine-checked counterexamples in `Papers/arxiv_2205_14473/Errata.lean` and the corresponding amended definitions and theorems across `Papers/arxiv_2205_14473/Defs.lean`, `Papers/arxiv_2205_14473/DescentBounds.lean`, and `Papers/arxiv_2205_14473/Convergence.lean`.

### 1. Missing Server Growth Factor `(2 - δ_s)` and Circular Constants in Summed Drift Bound (Appendix A, Lemma 7 / )

- **Source location**: `texfiles/supplementary_proof.tex`, Lemma 7, lines 341--357.
- **Note**:
  1. In Notation 1, the expected drift $M_t$ scales the server error term $\frac{L}{N}\sum_{i=1}^N \|e_t\|\|\Delta_t^{(i)}\|$ by $(2 - \delta_s)$ and the worker error term $\frac{L}{N^2}\sum_{i,j=1}^N \|e_t^{(i)}\|\|\Delta_t^{(j)}\|$ by $(2 - \delta_s)(2 - \delta_w)$. When substituting Lemma 2 and Lemma 3 into $\sum_{t=1}^T N_t$, the additive quantization offset term $\frac{\delta_s'}{\delta_s} + \frac{(2 - \delta_w)\delta_w'}{\delta_s \delta_w}$ inherits the leading factor $(2 - \delta_s)$. While Theorem 1 ( in `texfiles/efficient_Adam.tex`) includes this $(2 - \delta_s)$ factor, Lemma 7 in `texfiles/supplementary_proof.tex` omits $(2 - \delta_s)$ from its final term.
  2. In the display defining $C_1$ and $C_2$ inside Lemma 7 (`texfiles/supplementary_proof.tex`, lines 352--353), $C_1$ appears recursively inside its own denominator and $C_2$ replaces $C_1$ in the numerator of the second term; the non-circular expressions appear in Theorem 1 (`texfiles/efficient_Adam.tex`, line 68).
- **Lean 4 counterexample**: `Papers.arxiv_2205_14473.lemma7_notation1_counterexample` (and `lemma7_notation1_counterexample_exists`) in `Papers/arxiv_2205_14473/Errata.lean` constructs an explicit instance on `EuclideanSpace ℝ (Fin 1)` ($d = 1, N = 1, T = 10000$, `fairCoinMeasure` on `Bool`, constant $0$-smooth objective `errataZeroObjective`, symmetric $\pm 1$ unbiased stochastic gradients `errataStochGrad` with $G = 1$, $\alpha = 100, \beta = 0, \theta = \frac{1}{2}, \epsilon = 1$, `identityQuantizer` on workers, and `piecewiseErrataQuantizer` with $\delta_s = \frac{1}{20}$, $\delta_s' = 1000$ on the server) satisfying all standing assumptions where the uninflated bound without $(2 - \delta_s)$ fails strictly.
- **Amended Lean 4 theorems**: `Papers.arxiv_2205_14473.sum_adamNotationMt_le_of_quant` and `Papers.arxiv_2205_14473.sum_adamNotationMt_le` in `Papers/arxiv_2205_14473/DescentBounds.lean`.

### 2. Omission of `0` in Exponential Grid Quantizer (Section 2, Example 2 / )

- **Source location**: `texfiles/preliminary.tex`, Example 2, lines 30--32.
- **Note**: Defining the logarithmic quantization grid solely as positive powers of two $M = \{2^k, 2^{k+1}, \dots, 2^K\}$ (without $0$) violates the relative norm bound $\|Q(x)\| \le (2 - \delta)\|x\|$ of Definition 2 (`IsQuantizationMap` / `IsQuantizationMapOn`) near $0$ (for instance at $x = 2^{k-2} e_0$, where $\|x\| = 2^{k-2}$ while $\|Q(x)\| \ge 2^k$), even when restricted to the bounded box $\{x \mid \forall j, |x_j| \le 2^K + 2^{K-1}\}$.
- **Lean 4 counterexamples**: `Papers.arxiv_2205_14473.example2Quantizer_not_isQuantizationMapOn_box` and `Papers.arxiv_2205_14473.example2Quantizer_not_isQuantizationMap` in `Papers/arxiv_2205_14473/Errata.lean`.
- **Amended Lean 4 definitions and theorems**: `Papers.arxiv_2205_14473.logFloorQuantizer`, `LogFloorCode`, `card_logFloorCode`, `exists_logFloorCode_eq`, and `logFloorQuantizer_isQuantizationMapOn_box` in `Papers/arxiv_2205_14473/Defs.lean`.

### 3. Logarithmic Quantizer Complexity Constants, Domain Guard, and Bit Count (Section 3, Corollary 1 / )

- **Source location**: `texfiles/efficient_Adam.tex`, Corollary 1, lines 76--79, and `texfiles/supplementary_proof.tex`, lines 676--692.
- **Note**:
  1. With $\delta_s = \delta_w = \frac{1}{2}$ and $\delta_s' = \delta_w' = 2^k \sqrt{d}$ on the box $[-2^K - 2^{K-1}, 2^K + 2^{K-1}]^d$, the additive quantization error term in Theorem 1 equals $24 \cdot 2^k \sqrt{d} \frac{L \sqrt{G^2 + \epsilon d} C_3}{1 - \beta}$. Requiring this term to be at most $\frac{\varepsilon}{2}$ yields $2^k \le \frac{\varepsilon (1 - \beta)}{48 \sqrt{d} L \sqrt{G^2 + \epsilon d} C_3}$, with leading constant $48 \sqrt{d}$ rather than $24 d$ (note $24 d < 48 \sqrt{d}$ for $d \in \{1, 2, 3\}$; at $d = 1$ and equality with $24 d$, the additive error equals $\varepsilon > \varepsilon / 2$).
  2. In `adamPaperC5`, without a guard ensuring that the inner logarithmic sum is positive (equivalently $k < K$), the argument of the outer $\log_2$ can become strictly negative on valid hyperparameters.
  3. Including $0$ alongside the signed powers $\{\pm 2^m : k \le m \le K\}$ (`LogFloorCode k K`) yields $2(K - k) + 3$ codewords per coordinate rather than $2(K - k + 1)$, and Lemma 1 bounds $|\Delta_{t,j}^{(i)}| \le \frac{\alpha}{\sqrt{(1 - \gamma)\theta}}$ (tighter than $\frac{\alpha}{(1 - \gamma)\theta}$).
- **Lean 4 counterexamples**: `Papers.arxiv_2205_14473.corollary1_coeff_counterexample`, `Papers.arxiv_2205_14473.corollary1_coeff_lt_for_d_le_three`, `Papers.arxiv_2205_14473.corollary1_negative_log_arg`, and `Papers.arxiv_2205_14473.card_logFloorCode_gt` in `Papers/arxiv_2205_14473/Errata.lean`.
- **Amended Lean 4 theorems**: `Papers.arxiv_2205_14473.logFloorQuantizer_trajectory_in_box`, `Papers.arxiv_2205_14473.logFloorQuantizer_complexity`, and `Papers.arxiv_2205_14473.repaired_bit_complexity_quantization` in `Papers/arxiv_2205_14473/Convergence.lean`.

## Source & Attribution

- **Title**: *Efficient-Adam: Communication-Efficient Distributed Adam*
- **Author(s)**: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan Luo
- **Copyright**: Copyright © 2022 Congliang Chen, Li Shen, Wei Liu, Zhi-Quan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14473 (`arXiv:2205.14473v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2205.14473v1` (`bare_jrnl_new_sample4.tex`, covering all formal definitions, algorithms, assumptions, theorems, corollaries, and technical lemmas in Sections 2–3 and Appendix A via `texfiles/preliminary.tex`, `texfiles/efficient_Adam.tex`, and `texfiles/supplementary_proof.tex`; Section 4 empirical benchmarks in `texfiles/experiment.tex` contain no formal theorems and are outside scope; amended statements for Example 2, Lemma 7, and Corollary 1 are documented in `## Formalization Notes`).
- **Mathematical objects**: Objectives are formalized as differentiable functions `F : EuclideanSpace ℝ (Fin d) → ℝ` with `L`-Lipschitz gradient; stochastic gradients `g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)` are adapted to a discrete-time filtration `ℱ : Filtration ℕ mΩ.toMeasurableSpace` on a probability space `(Ω, volume)` with unbiased conditional expectation `volume[g t i | ℱ t] =ᵐ[volume] fun ω ↦ gradient F x_{t}(ω)`; server and worker quantizers/compressors act on `EuclideanSpace ℝ (Fin d)`.

## Module Overview

| Module | Contents | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2205_14473.lean` | Root umbrella re-exporting all formalization modules | All public definitions and theorems below |
| `Papers/arxiv_2205_14473/Defs.lean` | Stationarity, two-way quantizers, compressors, examples, algorithm state, virtual iterates, constants | `IsEpsStationary`, `IsQuantizationMap`, `IsQuantizationMapOn`, `IsCompressorMap`, `example1Quantizer`, `example2Quantizer`, `logFloorQuantizer`, `LogFloorCode`, `deadzoneQuantizer`, `no_finite_range_compressor`, `efficientAdamRun`, `adamDelta`, `adamDeltaBar`, `adamServerAvg`, `adamVirtualTilde`, `adamVirtualHat`, `adamC1`, `adamC2`, `adamC3`, `adamC4`, `adam_constants_nonneg` |
| `Papers/arxiv_2205_14473/UpdateBounds.lean` | Cumulative squared update norms, logarithmic scaled-gradient sums, cumulative update norms (Appendix A, Lemmas 4–6) | `adamScaledGradVec`, `sum_adamDelta_norm_sq_le`, `sum_scaled_grad_le`, `expected_sum_scaled_grad_le`, `sum_adamDelta_norm_le`, `expected_sum_adamDelta_norm_le` |
| `Papers/arxiv_2205_14473/ErrorFeedbackBounds.lean` | Coordinatewise update bounds and worker/server error-feedback bounds (Appendix A, Lemmas 1–3) | `adam_m_sq_le`, `adamDelta_coord_abs_le`, `adamDelta_norm_sq_le`, `eWorker_norm_le_of_quant`, `sum_eWorker_mul_delta_le`, `expected_sum_eWorker_mul_delta_le`, `eServer_norm_le_of_quant`, `sum_eServer_mul_delta_le`, `expected_sum_eServer_mul_delta_le` |
| `Papers/arxiv_2205_14473/StepDescent.lean` | Filtration-adapted conditional second moments, conditional preconditioners, trajectory bounds, one-step $L$-smoothness virtual descent | `adamCondSecondMoment`, `adamCondVHat`, `adamCondEtaHat`, `sum_adamCondVHat_ae_le`, `virtualHat_descent_le_of_quant`, `expected_virtualHat_descent_le_of_quant`, `expected_virtualHat_descent_le` |
| `Papers/arxiv_2205_14473/ConditionalDrift.lean` | Coordinatewise conditional update decomposition and one-step conditional inner-product recursion | `expected_inner_grad_delta_cond_le` |
| `Papers/arxiv_2205_14473/DescentBounds.lean` | Geometric drift unrolling, cumulative virtual-descent drift bound (Amended Lemma 7), uniform-pick gradient bound (Lemma 8) | `sum_adamNotationMt_le_of_quant`, `sum_adamNotationMt_le`, `expected_grad_norm_sq_uniform_le_of_quant`, `expected_grad_norm_sq_uniform_le` |
| `Papers/arxiv_2205_14473/Convergence.lean` | Telescoping descent, finite-horizon rate, Amended Theorem 1, Amended Corollary 1, Corollary 2 | `expected_F_adamVirtualHat_sub_le`, `expected_grad_norm_sq_rate`, `complexity_quantization`, `complexity_quantization_stationary`, `compressor_complexity`, `logFloorQuantizer_trajectory_in_box`, `logFloorQuantizer_complexity`, `repaired_bit_complexity_quantization` |
| `Papers/arxiv_2205_14473/ProductSpaceWitness.lean` | Product-space uniform random-iterate bridge, canonical filtered Rademacher stochastic gradients, and non-convex joint non-vacuity witnesses | `uniformFinPMF`, `expected_uniform_pick_eq`, `expected_grad_norm_sq_tau_eq`, `complexity_quantization_tau`, `compressor_complexity_tau`, `witnessObjective`, `WitnessSampleSpace`, `witnessMeasure`, `witnessFiltration`, `witnessStochGrad`, `witnessQuantizationComplexity`, `witnessCompressorComplexity`, `witnessLogFloorBitComplexity` |
| `Papers/arxiv_2205_14473/Errata.lean` | Machine-checked counterexamples and analyses for verified source discrepancies | `example2Quantizer_not_isQuantizationMap`, `lemma7_notation1_counterexample`, `corollary1_coeff_counterexample`, `corollary1_coeff_lt_for_d_le_three`, `corollary1_negative_log_arg`, `card_logFloorCode_gt` |
