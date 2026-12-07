# Formalization of *A Lanczos-type procedure for tensors* (`arXiv:2206.03730v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the tensor algebra, non-Hermitian tensor Lanczos algorithm, three-term
recurrences, matching moment property, block-polynomial framework, $\ast$-resolvent and matrix
continued fractions, breakdown/conditioning analysis, time-ordered exponential ODE discretization,
relative error measures, and exact Tensor Train rank bounds from
S. Cipolla, S. Pozza, M. Redivo-Zaglia, and N. Van Buggenhout,
*"A Lanczos-type procedure for tensors"* (`arXiv:2206.03730v1`).

## Formalization Notes

All references below refer to the compiled LaTeX source `time_lanc.tex`
of `arXiv:2206.03730v1`. Each item documents a minor displayed discrepancy under the paper's
standing assumptions, together with its compiling counterexample and amended statement in Lean 4
under `namespace Papers.arxiv_2206_03730`.

1. **Section 3.2 (line 357) — Step-2 normalization inner product and subscript**:
   - *Source text*: Displays
     $V_2 := \widehat{V}_2 \times \boldsymbol{\beta}_1^{-1}$ with
     $\boldsymbol{\beta}_1 = \widehat{W}_2^D * \widehat{V}_2 = \widehat{W}_2^D * V_1$.
   - *Discrepancy*: By the preceding biorthogonality condition (line 350),
     $\widehat{W}_2^D * V_1 = 0$, whereas $\widehat{W}_2^D * \widehat{V}_2 = \widehat{W}_2^D * (\boldsymbol{\mathcal{A}} * V_1)$
     is nonzero in breakdown-free steps; moreover, Algorithm 1 (lines 331, 337) sets $\boldsymbol{\beta}_1 = 0$
     and normalizes step $k = 1$ using $\boldsymbol{\beta}_2$ (`lanczosBeta ... 1`, 0-indexed).
   - *Counterexample & repair* (`BreakdownsAndErrors.lean`):
     `step2_normalization_discrepancy` constructs a breakdown-free `3 × 3 × 2 × 2` complex instance
     with $\widehat{W}_2^D * V_1 = 0 \ne I_2 = \widehat{W}_2^D * \widehat{V}_2$ and $\boldsymbol{\beta}_1 = 0 \ne \boldsymbol{\beta}_2 = I_2$.
     The identity $\widehat{W}_2^D * \widehat{V}_2 = \widehat{W}_2^D * (\boldsymbol{\mathcal{A}} * V_1)$ is proved in
     `lanczosWHat_starHyperVecInner_lanczosVHat_one`.

2. **Section 3.3 Eq. `(eq:Tcoeff)` (line 396) — Superdiagonal index shift in $\boldsymbol{\mathcal{T}}_n$**:
   - *Source text*: Defines the $(i_1, i_1 + 1)$ superdiagonal slice of $\boldsymbol{\mathcal{T}}_n$
     ($1 \le i_1 \le n - 1$) as $\boldsymbol{\gamma}_{i_1}$.
   - *Discrepancy*: Algorithm 1 (lines 335–340) uses $\boldsymbol{\gamma}_{i_1 + 1}$ at step $i_1$
     when rescaling $W_{i_1 + 1}^D$ and subtracting $V_{i_1} \times \boldsymbol{\gamma}_{i_1 + 1}$
     at step $i_1 + 1$, so Theorem 1 (`thm:3TRR`) requires the $(i_1, i_1 + 1)$ slice to be
     $\boldsymbol{\gamma}_{i_1 + 1}$ (`γ i₂.1` in 0-based indexing).
   - *Counterexample & repair* (`LanczosProcess.lean`):
     `unshifted_jacobiTensor_superdiag_counterexample` gives a breakdown-free `3 × 3 × 2 × 2`
     complex Lanczos run with invertible non-constant $\boldsymbol{\gamma}$ for which both compact
     three-term recurrences in `thm:3TRR` fail with unshifted $\boldsymbol{\gamma}_{i_1}$. The repaired
     `jacobiTensor` uses `γ i₂.1` and satisfies `lanczos_three_term_recurrence_V` and
     `lanczos_three_term_recurrence_W`.

3. **Section 3.4 (line 484) — Nonzero block count of $\boldsymbol{\mathcal{T}}_n$**:
   - *Source text*: States that the storage cost of $\boldsymbol{\mathcal{T}}_n$ is $3n - 1$
     nonzero elements (blocks).
   - *Discrepancy*: For any $n \ge 1$, the block-tridiagonal structure of $\boldsymbol{\mathcal{T}}_n$
     contains $n$ diagonal, $n - 1$ superdiagonal, and $n - 1$ subdiagonal block positions, totaling
     $3n - 2$ positions ($3n - 2 < 3n - 1$). In particular, for $n = 1$ there is only $1 < 3(1) - 1 = 2$
     block in total.
   - *Disproof & repair* (`BreakdownsAndErrors.lean`):
     `jacobiTensor_tridiag_card` proves the exact tridiagonal block count $3n - 2$, and
     `jacobiTensor_nonzero_block_card_lt_claimed` proves the strict upper bound $\le 3n - 2 < 3n - 1$
     for all $n \ge 1$ together with `Fintype.card (Fin 1 × Fin 1) < 3 * 1 - 1`.

4. **Section 4 (line 501) and Section 5.1 (line 591) — Missing square root in Frobenius norm formulas**:
   - *Source text*: Displays
     $\Vert \widehat{V}_{k+1}\Vert_F := \sum_{i,j,\ell} |(\widehat{V}_{k+1})_{i,j,\ell}|^2$ and
     $\Vert \boldsymbol{\mathcal{A}}\Vert_F := \sum_{i,j,k,l} |(\boldsymbol{\mathcal{A}})_{i,j,k,l}|^2$
     without an outer square root.
   - *Discrepancy*: Without the outer square root, these quantities measure $\Vert \cdot \Vert_F^2$
     rather than a norm, violating positive scalar homogeneity and subadditivity.
   - *Counterexamples & repair* (`FrobeniusNorm.lean`):
     `unrootedHyperVecSumSq_not_homog_and_not_subadd` and
     `unrootedTensor4SumSq_not_homog_and_not_subadd` exhibit nonzero complex tensors violating both
     homogeneity and the triangle inequality. The repaired norms `hyperVecFrobNorm` and
     `tensor4FrobNorm` include $\sqrt{\cdot}$ and match matrix Frobenius norms under flattening.

5. **Section 5 Eq. `(eq:star_resolvent)` (line 573) — Matrix factor order in the continued fraction**:
   - *Source text*: Displays
     $R_*(\boldsymbol{\mathcal{T}}_n)_{1,1,:,:} = (\widetilde{\boldsymbol{\alpha}}_1 - \boldsymbol{\beta}_2 (\widetilde{\boldsymbol{\alpha}}_2 - \cdots)^{-1} \boldsymbol{\gamma}_2)^{-1}$.
   - *Discrepancy*: Block Gaussian elimination on $\boldsymbol{\mathcal{I}}_* - \boldsymbol{\mathcal{T}}_n$
     places the superdiagonal factor $\boldsymbol{\gamma}_{k+1}$ on the left and the subdiagonal
     factor $\boldsymbol{\beta}_{k+1}$ on the right (`γ_{k+1} (...)⁻¹ β_{k+1}`), as also displayed
     in the $n = 3$, $\boldsymbol{\gamma}_k \equiv I_M$ formula on line 730. Because $M \times M$
     slices do not commute in general, reversing $\boldsymbol{\gamma}$ and $\boldsymbol{\beta}$
     gives a different matrix even when $\boldsymbol{\gamma}_k \equiv I_M$.
   - *Counterexample & repair* (`StarResolvent.lean`):
     `swapped_continued_fraction_counterexample` constructs a smooth $2 \times 2$ time-dependent ODE
     discretization ($M = 2, n = 2$, $\boldsymbol{\gamma} \equiv I_2$) where the Neumann series
     converges and both Schur denominators are invertible, yet the true `(0, 0)` slice matches
     `jacobiContinuedFraction` (`((1 - α 0) - γ 1 * (1 - α 1)⁻¹ * β 1)⁻¹`) and strictly differs
     from `((1 - α 0) - β 1 * (1 - α 1)⁻¹ * γ 1)⁻¹`.

6. **Section 5.2.1 (lines 659–663) — Sign reversal in the constant $3 \times 3$ tensor example**:
   - *Source text*: For $\boldsymbol{\mathsf{A}}$ on line 646 with diagonal entries $(-1, 0, -1)$ and
     off-diagonal entries $+1$, displays $\boldsymbol{\mathcal{A}}_{i_1,i_2,:,:}$ as $+\boldsymbol{\theta}$
     at $(1,1), (3,3)$, $\boldsymbol{0}$ at $(2,2)$, and $-\boldsymbol{\theta}$ off the diagonal.
   - *Discrepancy*: Under Eq. `(eq:block_matrix_formulation)` (lines 467–474),
     $\boldsymbol{\mathcal{A}}_{k,\ell,:,:} = \boldsymbol{\mathsf{A}}_{k,\ell} \boldsymbol{\theta}$ has
     the opposite signs ($-\boldsymbol{\theta}$ at $(1,1), (3,3)$ and $+\boldsymbol{\theta}$ off the
     diagonal); the displayed tensor equals the discretization of $-\boldsymbol{\mathsf{A}}$.
   - *Counterexample & repair* (`TimeOrderedDiscretization.lean`):
     `constExample_discretization_sign_discrepancy` and `discretizeMatrixODE_constExampleMatrix`
     prove the sign difference for all $a < b$ and $M \ge 2$.

7. **Section 5.3.1 (line 852) — Missing $2\pi$ factor in the weak-coupling NMR analytical propagator**:
   - *Source text*: For $U'(t) = -i 2\pi H(t) U(t)$ (lines 834, 850), displays
     $U(t) = \mathrm{diag}\{\exp(-i \alpha_k t - i \frac{\beta_k}{2\pi\nu}\sin(2\pi\nu t) - i \frac{\gamma_k}{4\pi\nu}\sin(4\pi\nu t))\}$.
   - *Discrepancy*: That formula differentiates to $-i H(t) U(t)$ (`hasDerivAt_masWeakDisplayedPropagator`)
     rather than $-i 2\pi H(t) U(t)$, omitting an outer $2\pi$ factor in the exponent.
   - *Counterexample & repair* (`TimeOrderedDiscretization.lean`):
     `masWeakHamiltonian_unscaled_formula_not_solution` exhibits the mismatch on the 4-spin
     $16 \times 16$ carrier ($\nu = 10^4$), and `timeOrderedExp_masWeakHamiltonian` proves the exact
     propagator with the $-2\pi i$ prefactor.

8. **Appendix A.2 Lemma 2 (`lemma:op:basis`, lines 1217–1221) — Boundary index $i = j = n$**:
   - *Source text*: States that $p_0, \dots, p_n$ and $q_0, \dots, q_n$ are biorthonormal with respect
     to $[\cdot, \cdot]_n$.
   - *Discrepancy*: As indicated in Eq. `(eq:lem:op:basis:Ei)` (line 1224), the $n$-dimensional
     Jacobi tensor $\boldsymbol{\mathcal{T}}_n$ only has basis elements $E_1, \dots, E_n$, giving
     biorthonormality for indices $0 \le i, j \le n - 1$; at $i = j = n$, $[q_n, p_n]_n$ need not equal
     $I_M$.
   - *Counterexample & repair* (`MatchingMoment.lean`):
     `jacobiBlockForm_index_n_counterexample` constructs a breakdown-free complex instance
     ($N = 3, n = 2, M = 2$) where $[q_2, p_2]_2 = 0 \ne I_2$, while
     `jacobiBlockForm_isBiorthonormalPolyPair` proves biorthonormality for $0 \le i, j < n$.

9. **Appendix A.2 Lemma 3 (lines 1246–1251) — Top odd moment $k = 2n - 1$**:
   - *Source text*: Claims that if $p_0, \dots, p_{n-1}$ and $q_0, \dots, q_{n-1}$ are biorthonormal
     with respect to both $[\cdot, \cdot]_{\boldsymbol{\mathcal{A}}}$ and $[\cdot, \cdot]_{\boldsymbol{\mathcal{B}}}$
     and $[1, 1]_{\boldsymbol{\mathcal{A}}} = [1, 1]_{\boldsymbol{\mathcal{B}}} = I_M$, then moments
     match for $k = 0, \dots, 2n - 1$.
   - *Discrepancy*: Shared biorthonormality up to degree $n - 1$ determines moments $0 \le k \le 2n - 2$,
     whereas matching the top odd moment $k = 2n - 1$ additionally requires
     $[q_{n-1}, \lambda * p_{n-1}]_{\boldsymbol{\mathcal{A}}} = [q_{n-1}, \lambda * p_{n-1}]_{\boldsymbol{\mathcal{B}}}$
     (which holds in Theorem `thm:mmp` by construction of $\boldsymbol{\mathcal{T}}_n$; line 1276 also
     writes $q_{2j-2}, p_{2j-2}$ instead of $q_{j-1}, p_{j-2}$).
   - *Counterexample & repair* (`MatchingMoment.lean`):
     `lemma3_top_odd_moment_counterexample` exhibits two normalized tensor block forms ($N = 3, n = 2, M = 2$)
     sharing $p_0, p_1, q_0, q_1$ whose moments differ at $k = 2n - 1 = 3$. The amended theorem
     `moments_eq_of_isBiorthonormalPolyPair` and `jacobiBlockForm_apply_top_eq` restore the full
     $0 \le k < 2n$ match in `lanczos_matching_moment_via_polynomials`.

## Source & Attribution

- **Title**: *A Lanczos-type procedure for tensors*
- **Author(s)**: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N. Van Buggenhout
- **Copyright**: Copyright © 2022 S. Cipolla, S. Pozza, M. Redivo-Zaglia, N. Van Buggenhout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03730 (`arXiv:2206.03730`, formalized from `arXiv:2206.03730v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, theorems, propositions, lemmas, benchmarks, and counterexamples are formalized
  strictly inside `namespace Papers.arxiv_2206_03730` under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external theorem
  assumptions.
- Algebraic results (associativity, Krylov subspaces, Lanczos three-term recurrences, matching
  moments, polynomial theory, full-dimension lucky breakdown) are stated over general
  `Semiring`/`CommRing`/`StarRing` scalars matching their mathematical generality rather than
  restricting unnecessarily to `ℂ`.
- Analytical ODE results build on `TauCeti.dysonSeriesLeft` (`timeOrderedExp`), Frobenius norms
  build on `Mathlib.Analysis.Matrix.Normed`, spectral conditioning builds on `Matrix.l2CondNumber`
  (`PaperLib.Analysis.Matrix.Perturbation`) and `Matrix.l2CondNumber_eq_div_singularValues`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`), and Tensor Train rank results build
  on `TensorTrain.TTDecomposition` and `TensorTrain.AdmitsTTWithRanks`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain`).
- **Source scope notes**:
  - The strong-coupling and pulse-wave NMR Hamiltonians (`masStrongHamiltonian`,
    `pulseWaveHamiltonian`) are formalized generically for arbitrary coupling matrices `B` and `C`,
    since the TikZ sparsity pattern files (`HamB.tikz`, `HamCbeta.tikz`) referenced in Sections
    5.3.2–5.3.3 are not present in the staged `arXiv:2206.03730v1` LaTeX bundle.
  - Floating-point numerical experiment tables and empirical solver outputs (`ode45`, `TT-toolbox`)
    in Section 5 are experimental observations; the formalization verifies the exact symbolic and
    analytical formulas, error-measure definitions (including strict denominator positivity and
    exact-arithmetic vanishing), and exact low-rank Tensor Train representations underlying those
    experiments.
- **Discrepancy notes**: Nine displayed typos/discrepancies in `arXiv:2206.03730v1` are
  documented, witnessed by Lean counterexamples, and repaired in `## Formalization Notes`.

## Module Map

Root import: `Papers.arxiv_2206_03730` (`Papers/arxiv_2206_03730.lean`).

1. **`Papers/arxiv_2206_03730/Defs.lean`** — Section 2 (`sec:pre`, Definitions 1–6,
   Tables 1–2): `Tensor4`, `HyperVec`, coordinate/block-matrix equivalences (`blockMatrixEquiv`,
   `blockMatrixRingEquiv`), `⋆`/`×`/`⊗ᵢ` operations, and Kronecker product correspondence.
2. **`Papers/arxiv_2206_03730/StarAlgebra.lean`** — Section 2 Lemma 1, Appendix A.1, and
   Section 3.1: associativity of all `⋆`-products, distributivity and `×`-bimodule laws, and
   commutativity/inner-product identities for lifted vectors `a ⊗ᵢ I_M` and `b̄ ⊗ᵢ I_M`.
3. **`Papers/arxiv_2206_03730/FrobeniusNorm.lean`** — Sections 4 & 5.1: `hyperVecFrobNorm`,
   `tensor4FrobNorm`, block-flattening isometries, submultiplicativity across all `⋆`/`×`
   products, and counterexamples to the unrooted squared-sum displays.
4. **`Papers/arxiv_2206_03730/KrylovSubspaces.lean`** — Sections 3.1–3.2 (`sec:KrylovSubspaces`,
   `def:bases`, `eq:biorthcond`, line 387): `MatrixPoly`, primal/dual tensor evaluations, primal and
   dual Krylov subspaces, `IsStarBiorthonormal`, and invertible rescaling identity.
5. **`Papers/arxiv_2206_03730/LanczosProcess.lean`** — Sections 3.2–3.3 (`alg:Lanczos`, `eq:3r`,
   `eq:3r:coeff`, `eq:Tcoeff`, `thm:3TRR`, `eq:recurrences`, `eq:tridiagproj`): Lanczos process,
   `IsBreakdownFreeLanczos`, `jacobiTensor`, compact 4-mode three-term recurrences, Petrov–Galerkin
   projection, and superdiagonal index-shift counterexample.
6. **`Papers/arxiv_2206_03730/TimeOrderedDiscretization.lean`** — Sections 1, 3.4, 5, 5.2.1, &
   5.3.1 (`eq:ODE`, `eq:mesh`, `eq:block_matrix_formulation`, `eq:heavisideDiscr`):
   `timeOrderedExp`, ODE existence/uniqueness/invertibility, commuting integral-exponential
   formula, `discretizeMatrixODE`, and exact propagators + discrepancy counterexamples for the
   constant `3 × 3` and MAS weak-coupling NMR benchmarks.
7. **`Papers/arxiv_2206_03730/MatchingMoment.lean`** — Section 3.3 (`thm:mmp`) & Appendix A.2
   (`appendix:mmp`, `lemma:op:basis`, Lemma 3): `lanczos_matching_moment` for general invertible
   rescalings `γ`, shift-invariant sesquilinear block forms, biorthonormal matrix polynomials,
   alternative polynomial proof, and Lemma 2 / Lemma 3 boundary counterexamples.
8. **`Papers/arxiv_2206_03730/StarResolvent.lean`** — Sections 5 & 5.2.1 (`eq:starres`,
   `eq:odeappro`, `eq:star_resolvent`): `starResolvent` Neumann series, contraction summability,
   `approxSampledSolution`, Schur-complement `jacobiContinuedFraction`, exact resolvent at lucky
   breakdown, `n = 3` unrescaled formula, and transposed factor-order counterexample.
9. **`Papers/arxiv_2206_03730/TensorTrainExamples.lean`** — Sections 5.2.2, 5.3.2, 5.3.3, & 5.4
   (`sec:TT_ranks`, `eq:TT_format_4`): `timeDepExampleMatrix`, `masStrongHamiltonian`,
   `pulseWaveHamiltonian`, 4-mode Tensor Train bridge, `tensor4Nnz`, `ttCompressionFactor`, exact
   bond-rank `(1, N, S, M, 1)` decompositions, and four-spin NMR parameter/compression checks.
10. **`Papers/arxiv_2206_03730/BreakdownsAndErrors.lean`** — Sections 3.2 (line 357), 3.4
    (lines 478–485), 4 (lines 492–524), & 5.1–5.2 (lines 587–641): step-2 normalization check,
    tridiagonal block and lower-triangular flop counts, lucky/serious breakdowns, full-dimension
    termination `n ≤ N`, `luckyCritV`/`luckyCritW`, spectral condition-number monitoring and
    optimal rescaling, basis polarization, and positive-denominator relative error measures.
