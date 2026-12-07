# Nested Neumann Matrix Inversion (`arXiv:2212.02406v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalization of Higher Order Methods for Fast Iterative Matrix
Inversion Suitable for GPU Acceleration* (`arXiv:2212.02406v3`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero `sorry`s,
inside `namespace Papers.arxiv_2212_02406`.

## Formalization Notes

This file records the eight mathematical, pseudocode, and complexity discrepancies observed when
formalizing *Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable
for GPU Acceleration* (`arXiv:2212.02406v3`, `nestedNeumann.tex`),
together with compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2212_02406/ErrataCounterexamples.lean) and repaired declarations.

### 1. Singular Positive Semidefinite Matrices (Eq. (2), Eq. (3), lines 62–68, 105, 161, 307)

- **Source statement**: The preprint states that trace normalization $\Theta_1 = 1/\mathrm{Tr}(W)$
  satisfies $\|I - \Theta_1 W\|_2 < 1$ for positive semidefinite (PSD) matrices $W$, and states
  Theorem (Eq. (9)) and Corollary 3 for PSD matrices $W$ (without requiring
  invertibility / positive definiteness).
- **Note**: Every nonzero singular PSD matrix has $0$ in its spectrum, so $I - \Theta W$ acts
  as the identity on $\ker(W)$ and satisfies $\|I - \Theta W\|_2 \ge 1$ for *every* matrix $\Theta$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.one_le_l2_opNorm_one_sub_mul_of_posSemidef_not_posDef`
    (`TracePreconditioning.lean`): general impossibility for any `PosSemidef` matrix that is not
    `PosDef`.
  - `Papers.arxiv_2212_02406.Wsing_posSemidef`, `Papers.arxiv_2212_02406.Wsing_ne_zero`,
    `Papers.arxiv_2212_02406.Wsing_no_contraction`, and
    `Papers.arxiv_2212_02406.Wsing_trace_inv_no_contraction` on `Wsing = !![1, 0; 0, 0]`.
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.l2_opNorm_one_sub_trace_inv_smul_lt_one` (requiring `W.PosDef` on
    `[Nonempty n]`) and
    `Papers.arxiv_2212_02406.l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one` (requiring
    `IsUnit A`).

### 2. Squared Norms in $\Theta_2(k)$ (Eq. (3), lines 67–68)

- **Source statement**: Defines $\Theta_2(k) = \frac{k \|W^k v\|_2^2}{(k+1) \|W^{k+1} v\|_2^2}$.
- **Note**: Squaring the Euclidean norms produces scaling of degree $-2$ in $W$ rather than
  $-1$, so $\Theta_2(k) W$ fails $\|I - \Theta_2(k) W\|_2 < 1$ even on scalar multiples of the
  identity when $\|W\|_2 \neq 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.powerQuotientPrecond_Wpq_one`,
    `Papers.arxiv_2212_02406.l2_opNorm_one_sub_powerQuotient_one` (`‖1 - Θ₂(1) • Wpq‖ = 1`),
    `Papers.arxiv_2212_02406.powerQuotientPrecond_Wpq_two`, and
    `Papers.arxiv_2212_02406.l2_opNorm_one_sub_powerQuotient_two_ge` (`5 / 3 ≤ ‖1 - Θ₂(2) • Wpq‖`)
    on `Wpq = (1 / 4) • 1`, `vpq = ![1, 0]`.
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.rayleighPowerPrecond` using unsquared norms
    $\frac{k \|W^k v\|_2}{(k+1) \|W^{k+1} v\|_2}$, with
    `Papers.arxiv_2212_02406.l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_iff`,
    `Papers.arxiv_2212_02406.eventually_l2_opNorm_one_sub_rayleighPowerPrecond_lt_one`,
    `Papers.arxiv_2212_02406.tendsto_rayleighPowerPrecond` (limit `‖W‖⁻¹`),
    `Papers.arxiv_2212_02406.l2_opNorm_one_sub_rayleighPowerPrecond_Wpq_lt_one`, and non-scalar
    instantiation `Papers.arxiv_2212_02406.W0_rayleighPowerPrecond_contraction_and_tendsto`.

### 3. Algorithms 1 & 2 Pseudocode and Minor Notation Slips (lines 118 vs 552, 229, 240–272, 281)

- **Source statement**:
  1. Algorithm 1 (line 240) and Algorithm 2 (line 263) set $\phi = \mathrm{Trace}(W)$ instead of
     $\phi = 1 / \mathrm{Trace}(W)$.
  2. Algorithm 2 (lines 266–269) sets $Z = B$, $P_{id} = 1 - Z \tilde{W}$, and loops
     $Z \leftarrow Z + P_{id}^k Z$.
  3. Minor notation slips appear in lines 79–81 ($Z_2^{-1}$, $W \tilde{Z}^{(n)}$), line 111
     ($\tilde{W} \approx \phi_L^{(i+1)}$), line 118 vs line 552 ($(i+1)(L+1)N^2$ vs $i(L+1)N^2$),
     and lines 229, 281 (`Algorithm 3.2` for Algorithm 2).
- **Note**: Setting $\phi = \mathrm{Trace}(W)$ causes spectral-norm blow-up (`‖1 - Tr(W) W‖ > 1`),
  and initializing $P_{id} = 1 - B \tilde{W}$ in Algorithm 2 stalls whenever $B \neq I$ (e.g., at
  $W = B = 2I$, where $P_{id} = 0$ and the loop returns $(1/2) I$ instead of $W^{-1} B = I$).
  In addition, Eq. (10) (line 118) writes $(i+1)(L+1)N^2$ additions instead of the
  $i(L+1)N^2$ additions in Eq. (47) (line 552), differing by $(L+1)N^2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.l2_opNorm_one_sub_trace_mul_Walg` (`‖1 - Walg.trace • Walg‖ = 7`).
  - `Papers.arxiv_2212_02406.alg2Buggy_Walg_one_sub_mul`,
    `Papers.arxiv_2212_02406.alg2BuggyLoop_Walg`,
    `Papers.arxiv_2212_02406.alg2Buggy_Walg_eq_half`, and
    `Papers.arxiv_2212_02406.alg2Buggy_Walg_ne_inv_mul` on `Walg = 2 • 1`.
  - `Papers.arxiv_2212_02406.denseNN_cost_line118_ne_line552` (for all `N ≥ 1`, line 118 differs
    from `denseNNOps N i L` matching Eq. (47) at line 552).
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.alg1DenseNN`, `Papers.arxiv_2212_02406.alg2SparseFactorizedNS`
    (using `φ = W.trace⁻¹` and `P = 1 - Wtilde`), `denseNNOps` (Eq. (47) for `1 ≤ L`, with
    `denseNNOps_eq_matMuls`), algebraic specifications `alg1DenseNN_eq_nestedNeumann`,
    `alg2SparseFactorizedNS_eq_neumannSeries_mul`, convergence
    `tendsto_alg1DenseNN_inv_of_posDef_nests`, `tendsto_alg2SparseFactorizedNS_of_posDef`, and
    `alg2SparseFactorizedNS_Walg`.

### 4. Corollary 4 Hybrid CNS Truncation Order (Eq. (19), line 192)

- **Source statement**: States that Eq. (19) produces a Neumann series of order $S = 3^{(i+1)T}$,
  and remarks that the outer summation can be factorized per Corollary 6 for $T \in \{2^s : s \in \mathbb{N}\}$.
- **Note**: Composing an outer $T$-term Neumann series (`T + 1` summands) with an inner
  $(i+1)$-step Chebyshev preconditioner (`3^{i+1}` terms) yields a single Neumann series of order
  $(T + 1) \cdot 3^{i+1} - 1$, not $3^{(i+1)T}$. At $i = 1, T = 1$, the actual order is $17$ while
  $3^{(1+1)\cdot 1} = 9$. Moreover, binary factorization applies to sums of $T + 1 = 2^s$ terms
  (i.e. $T = 2^s - 1$), rather than $T \in \{2^s\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.chebyshevNeumannSeries_Wcns_eq_17` and
    `Papers.arxiv_2212_02406.chebyshevNeumannSeries_Wcns_ne_9` on `Wcns = (1 / 2) • 1`.
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.chebyshevNeumannSeries_eq_neumannSeries` (order
    `(T + 1) * 3 ^ (i + 1) - 1`),
    `Papers.arxiv_2212_02406.newtonNeumannSeries_eq_neumannSeries` (order
    `(T + 1) * 2 ^ (i + 1) - 1`), and
    `Papers.arxiv_2212_02406.neumannSeries_two_pow_sub_one_eq_prod` (binary factorization at
    order `2 ^ s - 1`).

### 5. Proof 5 Norm Inequalities and Rate Upper Bound (Eq. (42), Eq. (44), Eq. (46), lines 506–547)

- **Source statement**: Defines $x_i = \phi_L^{(i)} - \phi_L^{(i-1)}$, omits the exponent $\alpha$
  on the LHS of Eq. (42) (line 518), asserts in Eq. (44) (lines
  528–533) that
  $\left\|\left[\sum_{n=(L+1)^{i-1}}^{(L+1)^i - 1} P^n \phi^{(0)}\right]^\alpha\right\| \ge
  \left\|\sum_{n=(L+1)^{i-1}}^{(L+1)^i - 1} P^{n\alpha} (\phi^{(0)})^\alpha\right\|$
  for $P = I - \phi^{(0)} \tilde{W}$, and concludes in Eq. (46) (line 544) that
  $\mu \le 1 / \|\phi^{(0)}\|^L$.
- **Note**: Even when $\tilde{W}$ is positive definite with $\|I - \tilde{W}\|_2 < 1$,
  $P = I - \phi^{(0)} \tilde{W}$ can have negative eigenvalues, causing alternating cancellation on
  the LHS of Eq. (44) (both for $\phi^{(0)} = 3 I$ and for the default $\phi^{(0)} = I$).
  Moreover, the true asymptotic rate is $C / C^{L+1} > 0$, which can strictly exceed
  $1 / \|\phi^{(0)}\|^L$.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.normpsd_counterexample_lhs`,
    `Papers.arxiv_2212_02406.normpsd_counterexample_rhs`, and
    `Papers.arxiv_2212_02406.normpsd_counterexample` (`9 / 64 < 45 / 64` for `phi2Err5 = 3 • 1`).
  - `Papers.arxiv_2212_02406.normpsd_default_init_counterexample` (`1 / 64 < 5 / 64` for default
    `φ₀ = 1` on `WtildeErr5 = (3 / 2) • 1`).
  - `Papers.arxiv_2212_02406.nestedNeumann_Wtilde_err5_sub_inv_norm`,
    `Papers.arxiv_2212_02406.nestedNeumann_Wtilde_err5_rate_ratio`, and
    `Papers.arxiv_2212_02406.nestedNeumann_Wtilde_err5_rate_exceeds` (`μ = 3 / 2 > 1 = 1 / ‖1‖^1`).
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.nestedNeumann_succ_sub_inv_eq`,
    `Papers.arxiv_2212_02406.l2_opNorm_nestedNeumann_succ_sub_inv_le`,
    `Papers.arxiv_2212_02406.exists_rate_tendsto_nestedNeumann_of_conj_isHermitian`,
    `Papers.arxiv_2212_02406.exists_rate_tendsto_nestedNeumann_of_isHermitian_residual`,
    `Papers.arxiv_2212_02406.exists_rate_tendsto_nestedNeumann_of_posDef_isHermitian`,
    `Papers.arxiv_2212_02406.exists_rate_tendsto_nestedNeumann_of_isHermitian_posDef`, and
    `Papers.arxiv_2212_02406.exists_rate_tendsto_nestedNeumann_of_isHermitian`.

### 6. Proof 6 Exponent and Logarithm Base (Eq. (50), lines 566–574)

- **Source statement**: Sets $\Gamma = (L + 1)^{K/(L+1) + 1} - 1$ (line 566), differentiates this as
  $K(L + 1)^{K/(L+1) - 1}(1 - \log_2(L + 1))$ (line 570), and concludes
  $\partial \Gamma / \partial L = 0 \iff L = e - 1$ (Eq. (50), line 574).
- **Note**: Two separate errors occur in lines 566–570:
  1. The derivative expression uses base-2 logarithm $\log_2(L + 1)$ instead of the natural
     logarithm $\ln(L + 1)$; at $L = e - 1$, $1 - \log_2(e) < 0$.
  2. With the spurious $+1$ exponent in $(L + 1)^{K/(L+1) + 1} - 1$, the actual derivative at
     $L = e - 1$ is $e^{K/e} \neq 0$ for every $K \in \mathbb{R}$, so $L = e - 1$ is not a critical
     point of that expression.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.one_sub_log_exp_sub_one`,
    `Papers.arxiv_2212_02406.one_sub_logb_two_exp_sub_one_lt_zero`, and
    `Papers.arxiv_2212_02406.one_sub_logb_two_exp_sub_one_ne_zero`.
  - `Papers.arxiv_2212_02406.nnOrderBudgetPlusOne_hasDerivAt_exp_sub_one_ne_zero`.
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.nnOrderBudget` (`(L + 1) ^ (K / (L + 1)) - 1`),
    `hasDerivAt_nnOrderBudget`, `deriv_nnOrderBudget_eq_zero_iff`, `nnOrderBudget_strictMonoOn`,
    `nnOrderBudget_strictAntiOn`, `nnOrderBudget_le_exp_sub_one`, and
    `isStrictMaxOn_nnOrderBudget_two`.

### 7. Sparse Factorization Costs, Combined CNS Order, and Proof 8 (Eq. (12), Eq. (24), lines 130–137, 222, 225, 231, 614–617)

- **Source statement**:
  1. In Eq. (12) (Corollary 1, lines 130–137), writes the sparse
     Nested Neumann cost as $C = \frac{L}{2}[i(\log_{L+1}(\gamma+1)(\log_{L+1}(\gamma+1)+1)+1]N^3 +
     [2i\log_{L+1}(\gamma+1)+1]N^3$ with $\gamma = (L+1)^{i+1} - 1$.
  2. In Eq. (24) (Corollary 6, line 222), writes the sparse factorized
     NS cost for $s = \log_2(\gamma + 1)$ stages as $\frac{s^2 + s - 1}{2} N^3 + s^2 N^2$.
  3. In line 231, asserts that preconditioning a factorized Neumann series of order
     $\gamma = 2^s - 1$ with $i$ Chebyshev iterations yields a Neumann series of order $3^i \gamma$
     (and line 225 writes order $\gamma - 1$ instead of $\gamma$).
  4. In Proof 8 (lines 614–617), sums $u_1 = 1$ through $u_f = s$ plus $2$ extra multiplications,
     and then concludes with $C = 2\log_2(\gamma + 1) N^3 + (\log_2(\gamma + 1) + 1) N^2$ (the
     stored dense cost Eq. (23)).
- **Note**:
  1. Eq. (12) has unmatched parentheses, puts $N^3$ on both terms,
     and evaluates at $L = 1$ ($s = i + 1$) to $\frac{1}{2}[i(i+1)(i+2)+1] + [2i(i+1)+1]$, which
     is never an integer for any $i \in \mathbb{N}$ and is cubic in $i$ rather than quadratic
     (`sparseFactorizedNSMatMuls (i + 1)`).
  2. In Eq. (24), $s^2 + s - 1$ is odd for all $s \ge 1$ so
     $(s^2 + s - 1)/2$ is never an integer; the exact multiplication count is
     $1 + s + \sum_{k=0}^{s-1} k = 1 + s + s(s - 1)/2$ (`(s^2 + s + 2)/2`). Moreover, only
     $s + 1$ matrix additions of cost $N^2$ occur (`1` for $P = I - \phi \tilde{W}$ and `s`
     additions for $I + P^{2^k}$ / $Z + P^{2^k} Z$, since repeated squaring $P^{2^k}$ performs no
     matrix additions), never $s^2$ (`s + 1 ≠ s^2` for all $s \in \mathbb{N}$).
  3. Composing $\gamma$-order Neumann (`2 ^ s` terms) with `i` Chebyshev steps (`3 ^ i` terms)
     yields total order $2^s \cdot 3^i - 1 = 3^i (\gamma + 1) - 1$, strictly greater than
     $3^i \gamma = 2^s \cdot 3^i - 3^i$ for all $i \ge 1, s \ge 1$.
  4. In Proof 8, $\bigl(\sum_{k=1}^s k\bigr) + 2 = 1 + s(s+1)/2 + 1 = \text{sparseFactorizedNSMatMuls } s + 1$
     differs by $1$ from `sparseFactorizedNSMatMuls s` for all $s \ge 1$, and the printed
     concluding formula is `denseFactorizedNSOps`, whereas `denseFactorizedNSOps N s < sparseFactorizedNSOps N s`
     for all $N \ge 1, s \ge 4$ (`13 < 16` at $N = 1, s = 4$).
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.cor1_sparseCost_coeff_odd`,
    `Papers.arxiv_2212_02406.cor1_sparseCost_not_int`, and
    `Papers.arxiv_2212_02406.cor1_sparseCost_ne_sparseFactorized`.
  - `Papers.arxiv_2212_02406.factorizationComplexity_coeff_odd`,
    `Papers.arxiv_2212_02406.factorizationComplexity_coeff_not_int`, and
    `Papers.arxiv_2212_02406.sparseFactorized_add_coeff_ne_sq`.
  - `Papers.arxiv_2212_02406.cor6_cns_order_off_by_one` and
    `Papers.arxiv_2212_02406.cor6_cns_order_off_by_one_witness` (at $i = 1, s = 1$: $3 < 5$).
  - `Papers.arxiv_2212_02406.proof8_arithmetic_sum_plus_two_ne_sparse`,
    `Papers.arxiv_2212_02406.proof8_dense_lt_sparse`, and
    `Papers.arxiv_2212_02406.proof8_dense_lt_sparse_witness` (`13 < 16` at $N = 1, s = 4$).
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.sparseFactorizedNSMatMuls`,
    `Papers.arxiv_2212_02406.sparseFactorizedNSOps`,
    `Papers.arxiv_2212_02406.sparseFactorizedNSMatMuls_eq_sum`,
    `Papers.arxiv_2212_02406.sparseFactorizedNSMatMuls_lt_unfactorized`,
    `Papers.arxiv_2212_02406.sparseFactorizedNSOps_lt_unfactorized`, and
    `Papers.arxiv_2212_02406.neumannSeries_chebyshevIter_two_pow_sub_one`.

### 8. Corollary 5 Condition-Number Iteration Threshold (Eq. (20), Eq. (21), lines 195–205)

- **Source statement**: States `i = 2 \log(\kappa(A))` (Eq. (20), citing Pan–Schreiber)
  and generalizes this to `i(L) = \log_{L+1}(2 [\kappa(A)]^{2 / \log_2(e)}) - 1` (Eq. (21)) as the
  maximum required number of nests/iterations for convergence.
- **Note**: Because $2 / \log_2(e) = 2 \ln 2 < 2$, the implied Neumann truncation order
  $(L + 1)^{i(L) + 1} = 2 \kappa(A)^{2 \ln 2}$ underestimates the true $\kappa(A)^2$ dependence
  (and omits the dimension factor $N = \mathrm{card}(n)$ and target tolerance scaling
  $\ln(\|A^{-1} B\| / \varepsilon)$) required for trace-normalized normal equations. Even on
  `ACor5 = diag(20, 1)` (`κ(ACor5) = 20`), `nnRequiredNests 1 ACor5.l2CondNumber < 6`, yet
  after `i = 6` nests at `L = 1` the solver error is still
  `‖nnLinearSystemApprox ACor5 1 1 6 - ACor5⁻¹ * 1‖ ≥ 273 / 401 > 1 / 2`.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_02406.ACor5`, `Papers.arxiv_2212_02406.A_cor5_isUnit`,
    `Papers.arxiv_2212_02406.A_cor5_l2CondNumber`,
    `Papers.arxiv_2212_02406.nnRequiredNests_exponent_lt_two`,
    `Papers.arxiv_2212_02406.cor5_nnRequiredNests_lt_six`, and
    `Papers.arxiv_2212_02406.cor5_nnRequiredNests_insufficient`.
- **Amended declarations**:
  - `Papers.arxiv_2212_02406.l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond` and
    `Papers.arxiv_2212_02406.l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb` (alongside
    `nnRequiredNests`, `nnRequiredNests_one`, and `nnRequiredNests_rpow_eq`, which record the
    algebraic identities of the paper's Eq. (21) formula).

## Source & Attribution

- **Title**: *Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU Acceleration*
- **Author(s)**: Marcus Engsig, Qingjie Yang (Fares Mehouachi is also listed on the title page of `nestedNeumann.tex` and acknowledged as supervisor)
- **Copyright**: Copyright © 2022 Marcus Engsig, Qingjie Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02406 (`arXiv:2212.02406v3`); arXiv cs.OH (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Axiom footprint**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero megatheorems.
- **Canonical carriers reused**: `Matrix` (`Mathlib.Data.Matrix.Basic`), Euclidean operator norms
  `Matrix.Norms.L2Operator` (`Mathlib.Analysis.CStarAlgebra.Matrix`), `Matrix.PosDef` /
  `Matrix.PosSemidef` / `Matrix.IsHermitian.spectral_theorem` (`Mathlib.Analysis.Matrix.PosDef`),
  Neumann units (`Mathlib.Analysis.Normed.Ring.Units`), `Matrix.l2CondNumber`
  (`PaperLib.Analysis.Matrix.Perturbation`), `Matrix.benIsraelStep` / `Matrix.benIsraelIter`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael`), and Hermitian spectral operator-norm
  identities (`TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`,
  `TauCeti.Analysis.Matrix.Spectrum`).
- **Repaired source discrepancies**: All eight mathematical, pseudocode, and complexity
  discrepancies identified during formalization (such as requiring `W.PosDef` rather than
  `W.PosSemidef`, homogeneous norms in the Rayleigh power-quotient preconditioner, `1 / Trace(W)`
  and `1 - Wtilde` in Algorithms 1–2, exact CNS truncation orders, natural-log optimality, sparse
  factorization cost terms, and Corollary 5's condition-number exponent) are documented with
  compiling counterexamples and amended theorems in [Formalization Notes](#formalization-notes).
- **Empirical figures**: `figures/figure_topology.png` and
  `figures/figure_rateofconvergence.png` are empirical Wishart/random
  matrix benchmark plots present in the source bundle (not included via `\includegraphics` in
  `nestedNeumann.tex`) and carry no formal theorem claims.

## Module Map

- [`Defs.lean`](Papers/arxiv_2212_02406/Defs.lean): `neumannSeries`, `powerQuotientPrecond`, `rayleighPowerPrecond`,
  `newtonStep`/`newtonIter`, `chebyshevStep`/`chebyshevIter`, `nestedNeumann`,
  `chebyshevNeumannSeries`, `newtonNeumannSeries`, `nnLinearSystemApprox`, functional models
  `alg1DenseNN`/`alg2SparseFactorizedNS`, and operation-count definitions (`denseNNMatMuls`,
  `denseNNOps`, `denseFactorizedNSOps`, `sparseFactorizedNSMatMuls`, `sparseFactorizedNSOps`).
- [`AlgebraicIdentities.lean`](Papers/arxiv_2212_02406/AlgebraicIdentities.lean): residual power laws, non-recursive
  product representation (Corollary 1), single truncated Neumann reduction (Corollary 2),
  Newton/Chebyshev/Ben-Israel–Cohen and hybrid CNS/NNS identifications (Corollary 4), binary
  power-of-two factorization (Corollary 6 / Proof 7), and algebraic specifications for Algorithms 1
  and 2.
- [`TracePreconditioning.lean`](Papers/arxiv_2212_02406/TracePreconditioning.lean): `PosDef` trace positivity and
  eigenvalue bounds, exact contraction characterization `‖1 - θ • W‖ < 1`, trace normalization
  contraction and singular PSD impossibility (Eq. (3)), Rayleigh power-quotient contraction and
  `‖W‖⁻¹` limit, and normal-equation setup `W = Aᴴ * A` (Corollary 3).
- [`OptimalityAndComplexity.lean`](Papers/arxiv_2212_02406/OptimalityAndComplexity.lean): continuous maximizer
  `L = Real.exp 1 - 1` and discrete integer global maximizer `L = 2` (Proof 6), operation-count
  identities and full scalar-op complexity comparisons (`denseNNMatMuls_lt_unfactorized`,
  `denseFactorizedNSOps_lt_unfactorized`, `sparseFactorizedNSMatMuls_lt_unfactorized`,
  `sparseFactorizedNSOps_lt_unfactorized`, Corollary 6), and the `a ^ 14` addition chain
  (Demonstration 8).
- [`Convergence.lean`](Papers/arxiv_2212_02406/Convergence.lean): convergence of `neumannSeries`, `nestedNeumann` (as
  `i → ∞` and `L → ∞`), Algorithms 1 and 2, `nnLinearSystemApprox` (Corollary 3),
  Newton/Chebyshev/CNS/NNS (Corollary 4), order-`(L + 1)` error recurrence and exact asymptotic
  rate limits for general `φ₀` (Proof 5), Corollary 5 formula identities (`nnRequiredNests`) and
  repaired condition-number thresholds (`l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond`,
  `l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb`), and `2 × 2` witnesses.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2212_02406/ErrataCounterexamples.lean): non-degenerate `2 × 2` joint
  satisfiability witnesses (`W0`, `A0`, `W0_rayleighPowerPrecond_contraction_and_tendsto`) and
  compiling counterexamples for all eight discrepancies in `## Formalization Notes`.

## Source Correspondence

| Source section / label (`nestedNeumann.tex`) | Lean declarations (`Papers.arxiv_2212_02406.*`) | Notes |
|:--- |:--- |:--- |
| §2.1 NS (Eq. (1), lines 55–59) | `neumannSeries`, `isUnit_of_l2_opNorm_one_sub_mul_lt_one`, `inv_sub_neumannSeries`, `l2_opNorm_neumannSeries_sub_inv_le`, `tendsto_neumannSeries_inv` | Ring identities + geometric spectral-norm convergence |
| §2.1 Normalization (Eq. (2), Eq. (3), lines 60–70) | `l2_opNorm_one_sub_smul_lt_one_iff`, `l2_opNorm_one_sub_trace_inv_smul_lt_one`, `l2_opNorm_one_sub_trace_inv_smul_le_one_sub_min`, `one_le_l2_opNorm_one_sub_mul_of_posSemidef_not_posDef`, `rayleighPowerPrecond`, `eventually_l2_opNorm_one_sub_rayleighPowerPrecond_lt_one`, `tendsto_rayleighPowerPrecond`, `W0_rayleighPowerPrecond_contraction_and_tendsto` | Repaired for `PosDef` (`Wsing_no_contraction`) and degree-`-1` Rayleigh quotient (Notes 1–2) |
| §2.2 NI (Eq. (4), Eq. (5), lines 74–84) | `scalar_newtonStep_inv`, `newtonStep`, `newtonIter`, `newtonStep_eq_benIsraelStep`, `newtonIter_eq_benIsraelIter`, `tendsto_newtonIter_inv` | Bridged to `PaperLib`'s `Matrix.benIsraelStep`/`benIsraelIter` |
| §2.3 CI (Eq. (6), Eq. (7), lines 88–97) | `scalar_chebyshevStep_inv`, `chebyshevStep`, `chebyshevIter`, `tendsto_chebyshevIter_inv` | Scalar derivation + matrix convergence |
| §2.4 NN Theorem & Cost (Eq. (9), Eq. (10), lines 104–121) | `nestedNeumann`, `l2_opNorm_one_sub_nestedNeumann_mul_lt_one`, `tendsto_nestedNeumann_inv_nests`, `tendsto_nestedNeumann_inv_depth`, `tendsto_nestedNeumann_inv_of_matrix_precond_nests`, `tendsto_nestedNeumann_inv_of_posDef_trace`, `denseNNMatMuls`, `denseNNOps`, `denseNNOps_eq_matMuls`, `denseNN_cost_line118_ne_line552` | Contraction + convergence in both `i` and `L`; exact `i * (L + 1)` addition term (Note 3) |
| Corollary 1 & Appendix 3 (Eq. (11), Eq. (12), Eq. (36), Eq. (37), lines 124–137, 430–466) | `nestedNeumann_succ_eq_sum_mul`, `commute_nestedNeumann_factor`, `nestedNeumann_succ_eq_prod_sum`, `nestedNeumann_succ_eq_listProd_sum`, `cor1_sparseCost_coeff_odd`, `cor1_sparseCost_not_int`, `cor1_sparseCost_ne_sparseFactorized` | Noncommutative `Finset.noncommProd` and `List.prod` forms; Eq. (12) (`lines 130–137`) refuted in Note 7 |
| Corollary 2 & Appendix 4 (Eq. (13), Eq. (39), lines 140–147, 468–493) | `geom_sum_pow_mul_eq_range`, `nestedNeumann_eq_neumannSeries`, `nestedNeumann_succ_eq_neumannSeries`, `nnOrderBudget_one_lt_two` | Single Neumann series of order `(L + 1)^i - 1`; `2^3 < 3^2` comparison |
| Corollary 3 (Eq. (14), Eq. (15), Eq. (16), lines 150–167) | `nnLinearSystemApprox`, `posDef_conjTranspose_mul_self_of_isUnit`, `l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one`, `inv_conjTranspose_mul_self_mul_conjTranspose`, `mul_eq_iff_eq_inv_conjTranspose_mul_self`, `l2_opNorm_nnLinearSystemApprox_sub_le`, `tendsto_nnLinearSystemApprox_nests`, `tendsto_nnLinearSystemApprox_depth` | Normal equations `W = Aᴴ * A` for nonsingular `A` |
| Corollary 4 (Eq. (17), Eq. (18), Eq. (19), lines 170–192) | `newtonStep_eq_neumannSeries_one`, `nestedNeumann_one_eq_newtonIter`, `nestedNeumann_one_eq_benIsraelIter`, `chebyshevStep_eq_neumannSeries_two`, `nestedNeumann_two_eq_chebyshevIter`, `chebyshevNeumannSeries`, `newtonNeumannSeries`, `chebyshevNeumannSeries_eq_neumannSeries`, `newtonNeumannSeries_eq_neumannSeries`, `tendsto_chebyshevNeumannSeries_inv_outer`, `tendsto_chebyshevNeumannSeries_inv_inner`, `tendsto_newtonNeumannSeries_inv_outer`, `tendsto_newtonNeumannSeries_inv_inner` | Repaired CNS order `(T + 1) * 3 ^ (i + 1) - 1` and binary-factorization order `T = 2 ^ s - 1` (Note 4: `chebyshevNeumannSeries_Wcns_ne_9`) |
| Corollary 5 (Eq. (20), Eq. (21), lines 195–205) | `nnRequiredNests`, `nnRequiredNests_one`, `nnRequiredNests_rpow_eq`, `inv_l2_opNorm_inv_sq_le_eigenvalues_conjTranspose_mul_self`, `re_trace_conjTranspose_mul_self_le`, `l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_le`, `l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond`, `l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb`, `cor5_nnRequiredNests_lt_six`, `cor5_nnRequiredNests_insufficient` | Formula identifications (`nnRequiredNests`), Note 8 disproof (`cor5_nnRequiredNests_insufficient`), and amended thresholds (`l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond`, `l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb`) |
| Corollary 6 & Appendix 7 (Eq. (22), Eq. (23), Eq. (24), Eq. (51), Eq. (52), lines 209–231, 580–595) | `geom_sum_two_mul`, `geom_sum_two_pow_eq_noncommProd`, `geom_sum_two_pow_eq_listProd`, `neumannSeries_two_pow_sub_one_eq_prod`, `neumannSeries_chebyshevIter_two_pow_sub_one`, `denseFactorizedNSOps`, `sparseFactorizedNSMatMuls`, `sparseFactorizedNSOps`, `sparseFactorizedNSMatMuls_eq_sum`, `denseFactorizedNSOps_lt_unfactorized`, `sparseFactorizedNSMatMuls_lt_unfactorized`, `sparseFactorizedNSOps_lt_unfactorized`, `sparseFactorized_add_coeff_ne_sq` | Binary factorization + repaired sparse `N^3` and `N^2` (`s + 1` vs `s^2`) counts and combined order `2^s * 3^i - 1` (Note 7) |
| §3 Pseudo Code (Algorithms 1 & 2, lines 234–275) | `alg1DenseNNLoop`, `alg1DenseNN`, `alg2SparseLoop`, `alg2SparseFactorizedNS`, `alg1DenseNN_eq_nestedNeumann`, `alg2SparseFactorizedNS_eq_neumannSeries_mul`, `tendsto_alg1DenseNN_inv_of_posDef_nests`, `tendsto_alg1DenseNN_inv_of_posDef_depth`, `tendsto_alg2SparseFactorizedNS_of_posDef` | Repaired `φ = (W.trace)⁻¹` and `P = 1 - Wtilde` (Note 3) |
| Appendix 1 & 2 (Proposition & Convergence, Eq. (26), Eq. (32), lines 300–428) | `one_sub_neumannSeries_mul`, `one_sub_nestedNeumann_succ_mul`, `one_sub_nestedNeumann_mul`, `l2_opNorm_nestedNeumann_sub_inv_le`, `tendsto_nestedNeumann_inv_nests`, `tendsto_nestedNeumann_inv_depth` | Full inductive contraction and convergence proofs |
| Appendix 5 (`5. Proof: Rate of Convergence`, Eq. (40), Eq. (42), Eq. (44), Eq. (46), lines 496–547) | `nestedNeumann_sub_inv_eq`, `nestedNeumann_succ_sub_inv_eq`, `l2_opNorm_nestedNeumann_succ_sub_inv_le`, `exists_rate_tendsto_nestedNeumann_of_conj_isHermitian`, `exists_rate_tendsto_nestedNeumann_of_isHermitian_residual`, `exists_rate_tendsto_nestedNeumann_of_posDef_isHermitian`, `exists_rate_tendsto_nestedNeumann_of_isHermitian_posDef`, `exists_rate_tendsto_nestedNeumann_of_isHermitian` | Direct order-`(L + 1)` residual recurrence and exact asymptotic rate limits for general `φ₀` (Note 5) |
| Appendix 6 (`6. Proof: Optimal Inception Depth`, Eq. (47), Eq. (48), Eq. (49), Eq. (50), lines 549–578) | `nnOrderBudget`, `hasDerivAt_nnOrderBudget`, `deriv_nnOrderBudget_eq_zero_iff`, `nnOrderBudget_strictMonoOn`, `nnOrderBudget_strictAntiOn`, `nnOrderBudget_le_exp_sub_one`, `three_pow_succ_gt_succ_cube`, `isStrictMaxOn_nnOrderBudget_two` | Natural-log derivative without spurious `+ 1` exponent (Note 6); `L = 2` integer optimum |
| Appendix 8 (`8. Demonstration`, lines 597–618) | `pow_fourteen_addition_chain`, `sum_range_eq_mul_pred_div_two`, `sparseFactorizedNSMatMuls_eq_sum`, `denseNNMatMuls_lt_unfactorized`, `denseFactorizedNSOps_lt_unfactorized`, `sparseFactorizedNSMatMuls_lt_unfactorized`, `sparseFactorizedNSOps_lt_unfactorized`, `proof8_arithmetic_sum_plus_two_ne_sparse`, `proof8_dense_lt_sparse` | `a ^ 14` addition chain, asymptotic cost dominance, and Proof 8 discrepancies (Note 7) |
