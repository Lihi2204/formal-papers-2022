# Spencer's Theorem in Nearly Input-Sparsity Time (`arXiv:2206.04549v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vishesh Jain, Ashwin Sah, and Mehtaab Sawhney, *"Spencer's theorem in
nearly input-sparsity time"* (`arXiv:2206.04549v1`), inside `namespace Papers.arxiv_2206_04549`
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems
and zero open-conjecture axioms.

## Formalization Notes

The notes below record discrepancies found in *Spencer's theorem in nearly input-sparsity time* by
Vishesh Jain, Ashwin Sah, and Mehtaab Sawhney (`arXiv:2206.04549v1`,
`main.tex`), together with the corresponding counterexamples
formalized in [`Errata.lean`](Papers/arxiv_2206_04549/Errata.lean) (verified under standard Lean axioms) and the
amended statements proved in the main formalization.

1. **Corollary 3.5 (`lem:submultiplicative`, `main.tex:379-382`) fails at $\delta = 0$**:
   - *Source statement*: Corollary 3.5 states that for a non-increasing function
     $C_{3.5} : [0, 1] \to \mathbb{R}_{>0}$, for all $0 \le \varepsilon \le c_{3.5}$,
     $\delta \in [0, 1]$, and $C \ge C_{3.5}(\delta)$,
     $$\mathbb{P}_{C' \sim \mathrm{Unif}[C, 2C]}\!\bigl[\mathrm{OPT}_A(C' + C \varepsilon) -
     \mathrm{OPT}_A(C') \le \delta \varepsilon \sqrt{n}\bigr] \ge 5/6,$$
     while line 393 of its proof divides by $\delta$ ($\delta^{-1}$).
   - *Counterexample* ([`erratum_corollary_3_5_counterexample_at_delta_zero`](Papers/arxiv_2206_04549/Errata.lean)):
     for every $C > 0$ and $\varepsilon > 0$, for all sufficiently large $n$ and the $1 \times n$
     all-ones matrix $A = \mathbf{1}_{1 \times n}$ ($\|A\|_{1 \to \infty} \le 1$,
     `allOnesRowMatrix n`), every $C' \in [C, 2C]$ satisfies
     $\mathrm{OPT}_A(C') < \mathrm{OPT}_A(C' + C\varepsilon)$ strictly
     (`optProgram_allOnesRowMatrix_lt_add`), so the event at $\delta = 0$ is empty and has measure
     $0 < 5/6$.
   - *Repair*: [`prob_optProgram_submultiplicative`](Papers/arxiv_2206_04549/GaussianStability.lean) restricts $\delta$ to
     $(0, 1]$ (`0 < δ` and `δ ≤ 1`), which suffices for `gaussProgram_spec` (evaluated at
     $\delta = 1/32$).

2. **Lemma 5.2 (`lem:low-regret`, `main.tex:586-610`) regret sign and recurrence index typo**:
   - *Source statement*: The display inequality at `main.tex:593` (and proof line `main.tex:607`)
     writes $\sup_{\ell \in [T]} \frac{1}{T}\bigl(\max_{x \in \mathcal{C}} \sum_{i=1}^\ell
     v_i^{\mathsf{T}} x - \sum_{i=1}^\ell v_i^{\mathsf{T}} x_i\bigr) \le \sqrt{2/T}$ (reversed
     sign relative to minimization over $v_i$). Moreover, `main.tex:589` writes
     $x_{i+1} = \mathrm{LRA}(v_i, x_{i-1})$ for $i \ge 1$ starting from $x_0 = 0$ (leaving
     $x_1 \in \mathcal{C}$ unspecified and decoupling even and odd iterates), whereas the proof
     (`main.tex:601-602`) uses $x_{t+1} = \mathrm{LRA}(v_{t+1}, x_t)$.
   - *Counterexamples* ([`erratum_lemma_5_2_recurrence_counterexample`](Papers/arxiv_2206_04549/Errata.lean)): on $n = 1$,
     $T = 8$, $\eta = \sqrt{2/T} = 1/2$, $\mathcal{C} = [-1, 1]^1$:
     - Under the literal $\max - \sum$ regret inequality at `main.tex:593` with constant
       $v_i = (1)$ and comparator $x_{\max} = (1) \in \mathcal{C}$ at $\ell = 8$, **both**
       `intendedLraSeq` (regret $31/16 > 1/2$) and `literalLraSeq 1 η v 0` (regret $7/4 > 1/2$)
       violate $\le \sqrt{2/T}$.
     - Even after correcting the regret sign to minimization
       $\frac{1}{T}\bigl(\sum_{i=1}^\ell v_i^{\mathsf{T}} x_i - \sum_{i=1}^\ell v_i^{\mathsf{T}} x
       \bigr) \le \sqrt{2/T}$, the literal recurrence `literalLraSeq` (`main.tex:589`) still
       violates $\le \sqrt{2/T}$: for constant $v_i = (1)$ with $x_1 = (1) \in \mathcal{C}$ and
       $x_{\min} = (-1)$ at $\ell = 8$ (regret $13/16 > 1/2$), and for alternating
       $w_i = ((-1)^{i-1})$ ($\|w_i\|_2 = 1$) even with $x_1 = (0)$ (regret $3/4 > 1/2$ at
       $\ell = 7$ against $(-1)$ and at $\ell = 8$ against $(0)$).
   - *Repair*: [`lra_low_regret`](Papers/arxiv_2206_04549/SumTree.lean) uses the intended update `lraIter` and the standard
     minimization regret sign
     $\frac{1}{T}\bigl(\sum_{t < \ell} \langle v_t, x_t \rangle - \sum_{t < \ell} \langle v_t, x
     \rangle\bigr) \le \sqrt{2/T}$ as used in `optimizeMinimax_prob_spec`.

3. **Proposition 2.4 (`prop:solve-program`, `main.tex:271-282, 470`) proof rescaling failure**:
   - *Source proof step*: While Proposition 2.4 holds for all $0 < C \le \sqrt{\log n}/3$ and
     $n \ge 100$, its proof at `main.tex:470` sets $z := (1 - (\log n)^{-3}) x$ for an approximate
     MWU solution $x \in [-1, 1]^n$ satisfying
     $\|Ax\|_\infty \le C\sqrt{n\log(m/n + 2)} + \sqrt{n}/(\log n)^3$.
   - *Counterexamples* ([`erratum_solve_program_rescaling_counterexample`](Papers/arxiv_2206_04549/Errata.lean) and
     [`erratum_solve_program_rescaling_unit_C_counterexample`](Papers/arxiv_2206_04549/Errata.lean)): whenever $n \ge 100$
     and $0 \le C \le 1/2$ (note $C \le \sqrt{\log n}/3$ holds since $\log 100 > 4$), the
     $n \times n$ matrix $A$ with first row all ones and remaining rows zero satisfies
     $\|A\|_{1\to\infty} \le 1$, yet an $x$ saturating row $0$ of the relaxed MWU bound has
     $(1 - (\log n)^{-3}) x \notin \Gamma_{A, C}$. Moreover, already at $C = 1$ with
     $m = 1, n = 100$ and $A = \mathbf{1}_{1 \times 100}$, the same rescaling gives
     $(1 - (\log 100)^{-3}) x \notin \Gamma_{A, 1}$.
   - *Repair*: [`solveProgram`](Papers/arxiv_2206_04549/SolveProgram.lean) scales the MWU slack and width tolerance by
     $S = \max(1, \lceil C^{-1} \rceil)$ using [`optimizePenaltyScaled`](Papers/arxiv_2206_04549/WidthReduction.lean),
     [`boostedRegularizedSolveScaled`](Papers/arxiv_2206_04549/WidthReduction.lean), and [`mwuLoop`](Papers/arxiv_2206_04549/SolveProgram.lean) and
     rescales the final iterate by $1 - (3(\log n)^2)^{-1}$, proving
     [`solveProgram_prob_spec`](Papers/arxiv_2206_04549/SolveProgram.lean) and [`solveProgram_spec`](Papers/arxiv_2206_04549/SolveProgram.lean)
     across all $0 < C \le \sqrt{\log n}/3$ (matching the standing $C > 0$ domain of $\Gamma_{A, C}$
     at `main.tex:318`; for $C < 0$ and $m \ge 1$, $\Gamma_{A,C}$ is empty, while at $C = 0$
     radial rescaling cannot repair additive MWU constraint violations), and retaining the uniform
     $10^{19}$ runtime bound in [`solveProgram_maxOps_le_of_one_le`](Papers/arxiv_2206_04549/SolveProgram.lean) for $1 \le C$.

4. **Theorem A.1 (`thm:sparse-coloring`, `main.tex:720-723`) requires $m, n \ge 2$**:
   - *Source statement*: Theorem A.1 states $\|Av\|_\infty \le C_{\mathrm{A.1}} \|A\|_{1 \to 2}
     \sqrt{(\log m)(\log n)}$ for arbitrary $A \in \mathbb{R}^{m \times n}$ without requiring
     $m, n \ge 2$. When $m = 1$ (including the regime $m < n / (\log n)^2$ at `main.tex:727`),
     $\sqrt{(\log 1)(\log n)} = 0$ even when $n$ is arbitrarily large.
   - *Counterexample* ([`erratum_sparse_coloring_unit_dim_counterexample`](Papers/arxiv_2206_04549/Errata.lean)): for
     every constant $C \in \mathbb{R}$ and every odd $n \ge 3$, on the $1 \times n$ all-ones
     matrix $A = \mathbf{1}_{1 \times n}$ (`allOnesRowMatrix n`, $\|A\|_{1 \to \infty} \le 1$),
     every sign vector $v \in \{\pm 1\}^n$ has $\|A v\|_\infty \ge 1 > 0 =
     C \|A\|_{1 \to 2} \sqrt{(\log 1)(\log n)}$.
   - *Repair*: [`sparseColoring_prob_spec`](Papers/arxiv_2206_04549/SparseColoring.lean) proves the unrestricted
     all-dimension bound $\|Av\|_\infty \le 4 \|A\|_{1 \to 2} \sqrt{\log(400m + 4)\log(400n + 4)}$
     (used directly in `FullColoring` and `MainColoring`), and
     [`sparseColoring_prob_log_spec`](Papers/arxiv_2206_04549/SparseColoring.lean) deduces
     $400 \|A\|_{1 \to 2} \sqrt{(\log m)(\log n)}$ for $m, n \ge 2$.

5. **Algorithm 1 (`algo:opt-actual`, `main.tex:652, 664, 686`) iteration count and weight update**:
   - *Source statement*: Algorithm 1 (`main.tex:652`) sets $T \leftarrow (\log m)\varepsilon^{-2}$
     (which equals $0$ when $m = 1$, breaking $\eta = \sqrt{2/T}$ in Lemma 5.2, and fails
     $T \ge 4\varepsilon^{-2}$ at $m = 2$ relative to `main.tex:691`), and `main.tex:664, 686`
     multiplies weights by $(1 - \eta v_t(j) + \eta^2 v_t(j)^2)$ (using the wrong linear sign for
     dual maximization over $\Delta_m$, reducing the weights of large-value coordinates).
   - *Counterexample* ([`erratum_algorithm_1_steps_and_weight_counterexample`](Papers/arxiv_2206_04549/Errata.lean)):
     verifies $(\log 1)(1/2)^{-2} = 0$, $(\log 2)(1/2)^{-2} < 4 / (1/2)^2$, and
     $1 - \frac{1}{2}\cdot 1 + (\frac{1}{2})^2 \cdot 1^2 < 1 <
     1 + \frac{1}{2}\cdot 1 + (\frac{1}{2})^2 \cdot 1^2$.
   - *Repair*: [`minimaxSteps`](Papers/arxiv_2206_04549/SublinearMinimax.lean) sets
     $T = 20{,}000{,}000 \cdot \lceil \varepsilon^{-1} \rceil^2 \cdot (2 \lfloor \log_2(m + n + 2) \rfloor + 5)$
     (ensuring $T \ge 4\varepsilon^{-2}$ for all $m, n \ge 1$ and $\varepsilon \in (0, 1)$, with
     explicit `1 ≤ m` and `1 ≤ n` dimension guards in
     [`optimizeMinimax_spec`](Papers/arxiv_2206_04549/SublinearMinimax.lean) matching $[m]$ and
     $[-1/\sqrt{n}, 1/\sqrt{n}]^n$), and [`quadFactor`](Papers/arxiv_2206_04549/SublinearMinimax.lean)
     sets $1 + \eta z + \eta^2 z^2$.

## Source & Attribution

- **Title**: *Spencer's theorem in nearly input-sparsity time*
- **Author(s)**: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney
- **Copyright**: Copyright © 2022 Vishesh Jain, Ashwin Sah, Mehtaab Sawhney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04549 (`arXiv:2206.04549v1`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Canonical shared carriers**: Matrix-sign discrepancy bodies (`Discrepancy.spencerBody`,
  `Discrepancy.spencerThreshold`), sign vectors (`Discrepancy.IsSignVector`), product standard
  Gaussian measures (`Discrepancy.gaussianPiFin`), Gaussian Lipschitz concentration
  (`ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith`),
  Spencer supersaturation (`Discrepancy.card_spencerSignSet_ge`), and the self-balancing walk
  (`Discrepancy.selfBalancingWalkPMF`, `Discrepancy.selfBalancingWalk_scaledMatrix_prob_ge`) are
  imported from `PaperLib` and `TauCeti`.
- **Operation counts & exact arithmetic**: Discrete randomized algorithms are packaged in
  `PMF`-backed `RandAlg` (`maxOps`), and continuous / kernel-based randomized algorithms
  (`partialColoringAlg`, `fullColoringRoundAlg`, `fullColoringStepAlg`, `fullColoringLoopAlg`,
  `fullColoringAlg`, `mainColoringAlg`) are packaged in `Measure`-backed `MeasRandAlg` (`RandAlg.lean`),
  linking each distribution `.dist` directly to its worst-case operation count `.maxOps` and the
  explicit `*Ops` runtime budgets in `PartialColoringStep`, `FullColoring`, and `MainColoring`.
  All algorithms are formalized over exact `ℝ` arithmetic (matching the paper's Remark *Numerical
  Precision Issues* at `main.tex:697-706`).
- **Formalization notes & repairs**: Five discrepancies in the preprint (Corollary 3.5 at $\delta = 0$, Lemma 5.2
  regret sign and recurrence index typo, Proposition 2.4 $(1 - (\log n)^{-3})x$ rescaling step,
  Theorem A.1 requiring $m, n \ge 2$ for $\sqrt{(\log m)(\log n)}$, and Algorithm 1 iteration count
  and weight update sign) are logged in `## Formalization Notes` with machine-checked
  counterexamples in [`Errata.lean`](Papers/arxiv_2206_04549/Errata.lean) and amended statements proved in the main
  pipeline.

## Module Inventory

| Module | Contents | Key Declarations |
| --- | --- | --- |
| [`MatrixNorms.lean`](Papers/arxiv_2206_04549/MatrixNorms.lean) | Matrix/vector norms, sparsity counts, submatrix restrictions, polytope scaling | `maxEntryNorm`, `maxColL2Norm`, `matrixNnz`, `heavyCols`, `spencerBody_add_smul_mem` |
| [`RandAlg.lean`](Papers/arxiv_2206_04549/RandAlg.lean) | Costed `RandAlg` & `MeasRandAlg` monads, `boostSuccess`, Hoeffding & Bernstein bounds | `RandAlg`, `MeasRandAlg`, `RandAlg.boostSuccess`, `prob_uniformSignVec_matVec_gt_le`, `prob_indepRoundSignVec_matVec_sub_gt_le` |
| [`GaussianStability.lean`](Papers/arxiv_2206_04549/GaussianStability.lean) | Section 3 & Proposition 2.3 (`prop:gauss-program`) | `optProgram`, `optProgram_le_sqrt_two_div_pi`, `optProgram_ge_sub_delta`, `prob_optProgram_submultiplicative`, `gaussProgram_spec` |
| [`SumTree.lean`](Papers/arxiv_2206_04549/SumTree.lean) | Online mirror descent, coordinate estimator, dynamic `SumTree`, supermartingales | `lraStep`, `lra_low_regret`, `coordEstimator_expectation`, `SumTree`, `SumTree.sample_dist_toReal` |
| [`SublinearMinimax.lean`](Papers/arxiv_2206_04549/SublinearMinimax.lean) | Section 5 (`prop:opt-actual`, `algo:opt-actual`, `clm:runtime`) | `optimizeMinimax`, `optimizeMinimax_maxOps_le`, `optimizeMinimax_prob_spec`, `optimizeMinimax_spec` |
| [`WidthReduction.lean`](Papers/arxiv_2206_04549/WidthReduction.lean) | Section 4 width-reduced oracle (`prop:oracle`, `prop:optimization`) | `lpMax_div_sqrt_le_two_sqrt`, `linDualObj_argmin_sign`, `optimizePenaltyScaled`, `optimizePenalty_spec`, `boostedRegularizedSolveScaled`, `regularizedSolve_spec` |
| [`SolveProgram.lean`](Papers/arxiv_2206_04549/SolveProgram.lean) | Proposition 2.4 (`prop:solve-program`) MWU + binary search | `mwuLoop`, `solveProgram`, `solveProgram_maxOps_le`, `solveProgram_prob_spec`, `solveProgram_spec` |
| [`SparseColoring.lean`](Papers/arxiv_2206_04549/SparseColoring.lean) | Theorem A.1 (`thm:sparse-coloring`) sparse vector balancing | `sparseColoring`, `sparseColoring_maxOps_le`, `sparseColoring_prob_spec`, `sparseColoring_prob_log_spec` |
| [`PartialColoringStep.lean`](Papers/arxiv_2206_04549/PartialColoringStep.lean) | Grid quantization, zero-padded column split, `partialColoringAlg` & budget | `partialColoring`, `partialColoringAlg`, `partialColoringOps`, `partialColoringAlg_maxOps_le`, `partialColoringOps_le` |
| [`PartialColoring.lean`](Papers/arxiv_2206_04549/PartialColoring.lean) | Theorem 2.2 (`thm:partial-coloring`) & non-vacuity witness | `partialColoring_spec`, `partialColoring_spec_with_ops`, `partialColoring_witnessMatrix_spec` |
| [`FullColoringStep.lean`](Papers/arxiv_2206_04549/FullColoringStep.lean) | Phase shrinkage, countable-support kernels, `MeasRandAlg` loop, geometric series | `HasCountableSupport`, `boostTrialAlg`, `fullColoringStepAlg`, `fullColoringLoopAlg`, `fullColoringRoundAlg` |
| [`FullColoring.lean`](Papers/arxiv_2206_04549/FullColoring.lean) | Theorem 2.1 (`thm:full-coloring`) all-dimension algorithm & proof | `fullColoring`, `fullColoringAlg`, `fullColoringOps_le`, `fullColoring_prob_spec`, `fullColoring_spec`, `fullColoring_spec_with_ops` |
| [`MainColoring.lean`](Papers/arxiv_2206_04549/MainColoring.lean) | Theorem 1.1 (`thm:main`) & Spencer set-system recovery (`eq:spencer`) | `mainColoring`, `mainColoringAlg`, `mainColoringOps_le`, `mainColoring_spec`, `mainColoring_spec_with_ops`, `mainColoring_setSystem_spec`, `spencer_set_system` |
| [`Errata.lean`](Papers/arxiv_2206_04549/Errata.lean) | Compiling counterexamples for `## Formalization Notes` | `erratum_corollary_3_5_counterexample_at_delta_zero`, `erratum_lemma_5_2_recurrence_counterexample`, `erratum_solve_program_rescaling_counterexample`, `erratum_solve_program_rescaling_unit_C_counterexample`, `erratum_sparse_coloring_unit_dim_counterexample`, `erratum_algorithm_1_steps_and_weight_counterexample` |
