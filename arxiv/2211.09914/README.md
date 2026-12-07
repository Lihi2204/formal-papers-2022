# Formalization of *State dependent delay maps: numerical algorithms and dynamics of projections* (`arXiv:2211.09914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *State dependent delay maps: numerical algorithms and dynamics of projections*
- **Author(s)**: J. D. Mireles James, Francis Motta, Vincent Naudot
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.09914 (`arXiv:2211.09914v1`); DOI: https://doi.org/10.1080/10586458.2024.2337910; Experimental Mathematics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all** formal definitions, constructions, lemmas, propositions, corollaries, and proofs from Sections 2–4 of `vn_fm_jmj_arch.tex` (`arXiv:2211.09914v1`), proven entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or `sorry`s. Consistent with the paper's presentation, Section 4's reduced-operator and orbit-approximation theorems are formalized in the friction-free case ($a = 0$, matching lines 1081–1083, while Section 3.2 handles linear friction $a \ge 0$), and Section 4.3 formalizes the single-step approximation and glued half-step $x_{1/2}$ comparison alongside the inductive global orbit constructions of Sections 3.1–3.2.

Sections 5–7 of the preprint ("Numerical Results", "Conclusions", and "Methods") report empirical numerical experiments on truncated Chebyshev projections, peak-to-peak plots, correlation-dimension estimates, and persistent-homology Wasserstein comparisons with no formal theorems or proofs.

Several literal statements in Sections 3.2 and 4.1–4.2 have mathematical discrepancies under their stated hypotheses: the friction Lipschitz threshold in Proposition 2, the $\frac{1}{\pi}$ prefactor in $\mu_q$, the omitted Jackson constant in Lemma 1, the missing $K_0 > 0$ hypothesis in Corollary 1, and the missing absolute value on $\varepsilon$ and spurious outer derivative in Lemma 2. Each of these five discrepancies is refuted under standard Lean axioms in [`Papers/arxiv_2211_09914/Errata.lean`](Papers/arxiv_2211_09914/Errata.lean), and all five—together with additional notation and proof discrepancies (including the Proposition 3 proof contraction estimate, Eq. (2), polynomial degree convention for $\mathbf{P}_q[t]$, and Section 4.3 domain notation)—are repaired with sharp hypotheses in the corresponding formalization modules and documented in [Formalization Notes](#formalization-notes).

## Module Overview

Everything is organized inside `namespace Papers.arxiv_2211_09914` and exported by [`Papers/arxiv_2211_09914.lean`](Papers/arxiv_2211_09914/):

- [`Basic.lean`](Papers/arxiv_2211_09914/Basic.lean) — Constant-delay Cauchy problem (`IsGlobalConstDelaySol`), inductive method of steps (`methodOfStepsPiece`, `methodOfStepsSol`, `isGlobalConstDelaySol_methodOfStepsSol`), Cubic Ikeda and Mackey–Glass families (`cubicIkedaF`, `mackeyGlassF`), time-rescaling equivalence (`rescaleSol`, `hasDerivAt_rescale_delay_iff`), $\mathbf{C}^{0,\ell}(I)$ (`C0LSet`, `lipschitz_of_mem_C0LSet`), supremum norms (`supAbsOn`, `derivSupNorm`), and the complete metric space $\mathbf{C}^{0,\ell}_0([0, 1/2])$ (`C0LZeroFun`).
- [`Contraction.lean`](Papers/arxiv_2211_09914/Contraction.lean) — Section 2 $C^n$ regularity of method-of-steps pieces (`methodOfStepsPiece_contDiffOn`) and Section 3.1 friction-free state-dependent delay theory: local/global solution predicates (`IsLocalStateDepDelaySol`, `IsGlobalStateDepDelaySol`), contraction operator $\mathbb{O}_z$ (`opOFun`, `opO`), Proposition 1 (`proposition_1_contraction`, `proposition_1_contraction_explicit`), Half-Stroboscopic fixed-point map (`halfStroboscopicO`) with $C^{r+1}$ regularity (`halfStroboscopicO_contDiffOn`), inductive half-step history (`halfStepHistoryO`), and global solutions under a priori bounds (`globalStateDepSol`, `isGlobalStateDepDelaySol_of_bounded`).
- [`FrictionContraction.lean`](Papers/arxiv_2211_09914/FrictionContraction.lean) — Section 3.2 linear-friction state-dependent delay theory: local/global solution predicates (`IsLocalFrictionStateDepDelaySol`, `IsGlobalFrictionStateDepDelaySol`), integrating-factor equivalence (`hasDerivAt_friction_iff_integral`), friction operator $\mathbb{J}_z$ (`opJFun`, `opJ`), repaired Proposition 2 (`proposition_2_friction_contraction`, `proposition_2_friction_contraction_explicit`), Half-Stroboscopic map (`halfStroboscopicJ`), and inductive global solutions (`halfStepHistoryJ`, `isGlobalFrictionStateDepDelaySol_of_bounded`).
- [`ChebyshevInterp.lean`](Papers/arxiv_2211_09914/ChebyshevInterp.lean) — Section 4.1 Lagrange–Chebyshev interpolation on $[0, 1/2]$ (`chebyshevInterpOp`, cosine expansion `chebyshevInterpOp_apply_eq_cosExpansion`, algebraic equivalence with nodal interpolation), cotangent sum $\mu_q$ (`muChebyshev`, `muChebyshev_eq_mul_chebyshevZeroEndpoint`, $O(\log q / q)$ endpoint decay and $\frac{1}{\pi}$ divergence), rescaled derivative identity (`derivSupNorm_chebyshevPullback`), repaired Lemma 1 (`lemma_1_chebyshev_interp_error_lebesgue`, `lemma_1_chebyshev_interp_error_endpoint`, `lemma_1_chebyshev_interp_error_C0LSet`, `lemma_1_chebyshev_interp_error_log`), sharpness counterexample (`exists_mem_C0LSet_chebyshevInterpOp_gap`), uniform convergence (`tendsto_chebyshevInterpOp_of_mem_C0LSet`), geometric analytic rate on Bernstein ellipses (`norm_chebyshevInterpOp_sub_le_of_analytic`), and repaired Corollary 1 (`corollary_1_uniform_bound`, `exists_chebyshevInterpOp_error_le`).
- [`ReducedOperator.lean`](Papers/arxiv_2211_09914/ReducedOperator.lean) — Section 4.2 second-order composition bounds (`comp_deriv_bounds_of_contDiff`), repaired Lemma 2 (`compDelayMap`, `lemma_2_comp_deriv_dist_le`), closedness of $\mathbf{P}_q[t]$ (`polySubspaceHalf_eq_fixed`, `isClosed_polySubspaceHalf`), complete polynomial metric subspace $\mathbf{P}_q[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$ (`ReducedC0LZeroFun`), reduced operator $\mathbb{O}_{z,q}$ (`reducedIntegrand`, `opOqFun`, `opOqOnFull`, `opOq`), repaired Proposition 3 (`proposition_3_reduced_contraction`, `proposition_3_reduced_contraction_explicit`), and reduced fixed point (`halfStroboscopicOq`).
- [`OrbitApproximation.lean`](Papers/arxiv_2211_09914/OrbitApproximation.lean) — Section 4.3 orbit construction: widened operator $\mathbb{O}_z^{\mathrm{wide}}$ (`widenC0LZeroFun`, `opOWide`, `dist_opOWide_le`), uniform Chebyshev error (`exists_chebyshev_error_le_quarter_div_tau`), operator closeness (`dist_opOWide_opOqOnFull_le`, `dist_opOWide_opOq_le`), Picard iteration (`exists_iterate_opOq_dist_le`), step approximation (`step_orbit_approximation`, `step_orbit_approximation_from_C0LZeroFun`), glued approximate half-step $x_{1/2}$ (`approxStepSol`, `approxHalfStep`, `approxHalfStep_dist_exact_le`), and simultaneous joint non-vacuity witness on Cubic Ikeda (`cubicIkeda_joint_nonvacuity`).
- [`Errata.lean`](Papers/arxiv_2211_09914/Errata.lean) — Counterexamples proved under standard Lean axioms (`erratum_prop2_friction_lipschitz_counterexample`, `erratum_muChebyshev_pi_factor`, `erratum_lemma1_jackson_constant_counterexample`, `erratum_cor1_zero_K0_counterexample`, `erratum_lemma2_neg_eps_counterexample`).

Reusable Chebyshev interpolation prerequisites developed for Section 4.1 are organized in `PaperLib/NumericalAnalysis/Approximation/` (`ChebyshevZeroLebesgue.lean`, `ChebyshevZeroRates.lean`, and `ChebyshevZeroSharpness.lean`).

## Verification

Verified on Lean `v4.36.0` (`Mathlib`, `TauCeti`, and `PaperLib` dependencies) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`, confirming standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical and typographical discrepancies identified during formalization of J. D. Mireles James, Francis Motta, and Vincent Naudot, *State dependent delay maps: numerical algorithms and dynamics of projections* (`arXiv:2211.09914v1`, source file `vn_fm_jmj_arch.tex`). Counterexamples are formalized and verified under standard Lean axioms in `Papers/arxiv_2211_09914/Errata.lean`.

### 1. Constant-Delay Equation Typo (`vn_fm_jmj_arch.tex:350`, Eq. (2))

- **Source text**: Section 2 (lines 348–352, Eq. (2)) writes $y'(t) = F(x(t - \delta(x(t))))$ with $x$ on the right-hand side instead of $y$.
- **Formalization note**: The Cauchy problem uses $y$ consistently throughout (`y'(t) = F(y(t - \delta(y(t))))`), matching the rescaling $x(t) = y(\tau t)$ in Section 3.

### 2. Friction Lipschitz Invariance Threshold and Parameter Range in Proposition 2 (`vn_fm_jmj_arch.tex:1009–1044`)

- **Source statement**: Section 3.2 (lines 1009–1044, Proposition 2) states $\ell \ge \tau K_0 + a\tau M$ and writes Proposition 2 for $0 \le \varepsilon \le \varepsilon_0$, with $\mathbb{J}_z : \mathbf{C}^{0,\ell}[(0,1/2)] \to \mathbf{C}^{0,\ell}[(0,1/2)]$ (line 1013) and $\mathbf{C}^0([0,1/2])$ (line 1044) omitting the subscript $0$ / closed domain $\mathbf{C}^{0,\ell}_0([0, 1/2])$, and leaves $a \ge 0$ implicit in the statement.
- **Discrepancy**: For $a > 0$, $\tau > 0$, $M > 1$, and $K_2 = M + \tau K_0 / 2$, choosing $\ell = \tau K_0 + a\tau M$ is insufficient to keep $\mathbb{J}_z(\mathbf{C}^{0,\ell}_0([0, 1/2])) \subseteq \mathbf{C}^{0,\ell}_0([0, 1/2])$: differentiating the integral definition of $\mathbb{J}_z(w)$ yields
  $$\mathbb{J}_z(w)'(t) = -a\tau\,\mathbb{J}_z(w)(t) + \tau F(z(t - 1 + \varepsilon w(t))),$$
  and since $|\mathbb{J}_z(w)(t)|$ can grow past $M$ toward $K_2 = M + \tau K_0 / 2$, the derivative bound requires $\ell \ge \tau K_0 + a\tau K_2$.
- **Witness & repair**: `Papers.arxiv_2211_09914.erratum_prop2_friction_lipschitz_counterexample` constructs smooth $F(\xi) = 300\xi$, $a = 1$, $\tau = 1$, $M = 2$ ($K_0 = 600$, $K_2 = 302$, $\ell = \tau K_0 + a\tau M = 602 < 902 = \tau K_0 + a\tau K_2$), $z(u) = 2 - 4\sin^{16}(2\pi u)$, and constant $w \equiv 2 \in \mathbf{C}^{0,\ell}_0([0, 1/2])$ such that $|\mathbb{J}_z(w)'(1/4)| > \ell$ for all $\varepsilon \in [0, 1/200000]$.
  The repaired contraction theorems `Papers.arxiv_2211_09914.proposition_2_friction_contraction` and `proposition_2_friction_contraction_explicit` require $a \ge 0$ and $\ell \ge \tau K_0 + a\tau K_2$ (with $K_2 = M + \tau K_0/2$) on $\mathbf{C}^{0,\ell}_0([0, 1/2])$, and hold symmetrically for all $|\varepsilon| \le \varepsilon_0$.

### 3. Degree Convention for $\mathbf{P}_q[t]$ (`vn_fm_jmj_arch.tex:1094`)

- **Source text**: Line 1094 introduces $\mathbf{P}_q[t]$ as polynomials "of degree less than $q - 1$", whereas line 1111 defines $P_q(\hat h)(u) = \sum_{j=0}^{q-1} c_j T_j(u)$ (degree $\le q - 1$) and line 1850 writes "degree equal or less than $q - 1$".
- **Formalization note**: Consistent with lines 1111 and 1850 (and $\mathcal{L}_{q-1}(G_{\mathbf{f}}) \in \mathbf{P}_{q-1}[t]$ integrating to degree $\le q - 1$ in the reduced operator $\mathbb{O}_{z,q}$), `polySubspaceHalf q` formalizes polynomials of degree $\le q - 1$.

### 4. Prefactor in $\mu_q$ (`vn_fm_jmj_arch.tex:1181, 1252`, Lemma 1)

- **Source text**: Lemma 1 (lines 1181 and 1252) writes
  $$\mu_q = \frac{1}{\pi}\sum_{j=0}^{q-1}\cot\left(\frac{(j+1/2)\pi}{2q}\right) = \frac{2}{\pi}\log(q) + 0.9625 + \mathcal{O}(1/q).$$
- **Discrepancy**: In Mason and Handscomb (*Chebyshev Polynomials*, Eq. (2.25) / Corollary 6.14A), the endpoint Lebesgue constant for the $q$ Chebyshev zeros carries the prefactor $\frac{1}{q}$, not $\frac{1}{\pi}$:
  $$\Lambda_q(1) = \frac{1}{q}\sum_{j=0}^{q-1}\cot\left(\frac{(2j+1)\pi}{4q}\right).$$
  With the literal prefactor $\frac{1}{\pi}$, one has $\mu_q = \frac{q}{\pi}\Lambda_q(1)$, which underestimates $\Lambda_q(1)$ for $1 \le q \le 3$, exceeds it for $q \ge 4$, and causes $\frac{1 + \mu_q}{4q} \to +\infty$ as $q \to \infty$ rather than $0$.
- **Witness & repair**: `Papers.arxiv_2211_09914.muChebyshev_eq_mul_chebyshevZeroEndpoint`, `tendsto_one_add_muChebyshev_div_four_mul_atTop_atTop`, and `erratum_muChebyshev_pi_factor` formalize both the exact $\frac{q}{\pi}$ ratio and unbounded divergence from $\frac{2}{\pi}\log q + 0.9625$; `tendsto_one_add_chebyshevZeroEndpoint_div_four_mul_atTop` proves $\frac{1 + \Lambda_q(1)}{4q} \to 0$ using `Polynomial.Chebyshev.chebyshevZeroEndpoint q`.

### 5. Omitted Jackson Constant in Lemma 1 (`vn_fm_jmj_arch.tex:1153–1247`)

- **Source statement**: Lemma 1 (lines 1169 and 1219) bounds the approximation error on $[-1, 1]$ by $\mathbf{m}(1/q)(1 + \mu_q)$ (with factor $1$) and consequently asserts $\sup_{0 \le t \le 1/2}|\mathcal{L}_q(\mathbf{g})(t) - \mathbf{g}(t)| \le \frac{1 + \mu_q}{4q}|\mathbf{g}|_1$.
- **Discrepancy**: Even after replacing $\mu_q$ with the true endpoint Lebesgue constant $\Lambda_q(1)$, Jackson's theorem on $[-1, 1]$ carries a universal Jackson constant $C_{\mathrm{J}} > 1$ (e.g., Mason–Handscomb Corollary 6.14A includes the constant from Theorem 6.6). Dropping $C_{\mathrm{J}}$ yields a bound violated by smooth $1$-Lipschitz functions even for $q \ge 2$.
- **Witness & repair**: `Papers.arxiv_2211_09914.exists_mem_C0LSet_chebyshevInterpOp_gap` and `erratum_lemma1_jackson_constant_counterexample` construct, for every $L > 0$, a $q \ge 2$ and smooth $g \in \mathbf{C}^{0,L}([0, 1/2])$ with $|g|_1 \le L$ whose uniform error $\|\mathcal{L}_q(g) - g\|_\infty$ strictly exceeds $\frac{1 + \Lambda_q(1)}{4q}L$. The repaired Lemma 1 theorems `lemma_1_chebyshev_interp_error_lebesgue`, `lemma_1_chebyshev_interp_error_endpoint`, `lemma_1_chebyshev_interp_error_C0LSet`, and `lemma_1_chebyshev_interp_error_log` establish the universal $O(\frac{1 + \log q}{q})|g|_1$ estimates with an explicit Jackson-type constant.

### 6. Omitted Hypothesis $K_0 > 0$ in Corollary 1 (`vn_fm_jmj_arch.tex:1296–1316`)

- **Source statement**: Corollary 1 assumes only $L > 0$ and asserts $|\mathcal{L}_q(\mathbf{g}) - \mathbf{g}|_0 \le K_0$ for all $q \ge q_0(L)$ and all $\mathbf{g} \in \mathbf{C}^{0,L}([0, 1/2])$.
- **Discrepancy**: By definition in Section 3.1, $K_0 = \sup_{|\xi| \le M} |F(\xi)| \ge 0$, which vanishes when $F \equiv 0$ on $[-M, M]$. When $K_0 = 0$, the conclusion forces $\mathcal{L}_q(\mathbf{g}) = \mathbf{g}$ for every $\mathbf{g} \in \mathbf{C}^{0,L}([0, 1/2])$, which is impossible for any fixed polynomial order $q$.
- **Witness & repair**: `Papers.arxiv_2211_09914.erratum_cor1_zero_K0_counterexample` and `exists_mem_C0LSet_norm_chebyshevInterpOp_sub_pos` construct, for $F \equiv 0$ and every $L > 0$ and $q \ge 1$, a smooth $g \in \mathbf{C}^{0,L}([0, 1/2])$ satisfying $\|\mathcal{L}_q(g) - g\|_\infty > 0$. `Papers.arxiv_2211_09914.corollary_1_uniform_bound` formalizes the repaired corollary under `0 < K₀` (while Section 4.2 handles $K_0 = 0$ separately when needed).

### 7. Sign of $\varepsilon$ and Spurious Derivative in Lemma 2 (`vn_fm_jmj_arch.tex:1611–1647`)

- **Source statement**: Section 4.2 Lemma 2 assumes $0 \le |\varepsilon| < \varepsilon_0$ and writes
  $$\left|\left(\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2\right)'\right|_1 \le \varepsilon \left(\frac{(1 + \varepsilon L) k_2}{2} + k_1\right) \mathbf{d}(w_1, w_2).$$
- **Discrepancy**:
  1. When $-\varepsilon_0 < \varepsilon < 0$, the right-hand side is negative while the left-hand side norm is strictly positive for generic pairs $w_1 \neq w_2$ (lines 1768, 1771, 1780, 1789, and 1804–1813 omit absolute values around $\varepsilon$).
  2. By definition (line 716), $|g|_1 = \sup_{0 < t < 1/2} |g'(t)|$, so the outer prime in $|(\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2)'|_1$ differentiates twice ($\sup_t |(\mathbf{H}\circ W_1 - \mathbf{H}\circ W_2)''(t)|$), matching neither the lemma's proof (which bounds $|(\mathbf{H}\circ W_1 - \mathbf{H}\circ W_2)'(t)|$) nor the corresponding estimate in the proof of Proposition 3 (which applies $|\cdot|_1$ without the outer prime). For smooth $w_1 \in C^\infty \cap \mathbf{C}^{0,L}_0([0, 1/2])$ with large second derivative, the literal double-derivative norm is unbounded relative to $\mathbf{d}(w_1, w_2)$.
- **Witness & repair**: `Papers.arxiv_2211_09914.erratum_lemma2_neg_eps_counterexample` proves both failures under all stated hypotheses of Lemma 2. `Papers.arxiv_2211_09914.lemma_2_comp_deriv_dist_le` establishes the repaired bound for $|\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2|_1$ with $|\varepsilon|$ in place of $\varepsilon$.

### 8. Notation, Threshold, and Contraction Proof Details in Proposition 3 (`vn_fm_jmj_arch.tex:1565–2115`)

- **Source text & discrepancies**:
  - **Line 1565**: Redefines $K_2 = M + \tau K_0$ (after $K_2 = M + \tau K_0 / 2$ in Section 3.1), matching line 1921.
  - **Line 1594**: Writes $\mathbf{P}_{q,0}[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$ and mixes $\omega_1, \omega_2$ with $w_1, w_2$.
  - **Lines 1892–1896**: Quantifies $0 < t < 1/2$ while writing $G_\omega'(s)$ and unbalanced parentheses $K_1(\ell(1 + \varepsilon\ell)$.
  - **Line 2071**: Writes scalar $L$ instead of $\mathbf{L}$ from line 2034.
  - **Lines 2106–2115**: Bounds ${\bf d}(\mathbb{O}_{z,q}(w_1), \mathbb{O}_{z,q}(w_2)) = \sup_{0 < t < 1/2} \tau |\mathcal{L}_{q-1}(G_{w_1} - G_{w_2})(t)|$ by integrating over $[0, 1/2]$ and introducing a spurious factor $1/2$ on the right-hand side ($\varepsilon \tau \ell \frac{K_1}{2}$ instead of $\varepsilon \tau \ell K_1$). Without that spurious factor $1/2$, choosing $\varepsilon_0 \le \frac{1}{\tau \ell K_1}$ only guarantees factor $1$, whereas strict $1/2$-contraction requires $\varepsilon_0 \tau \ell K_1 < 1$ (e.g., $\varepsilon_0 \le \frac{1}{2\tau \ell K_1}$ in `proposition_3_reduced_contraction_explicit`, matching Proposition 3's existence of a valid $\varepsilon_0 > 0$).
- **Formalization note**: `proposition_3_reduced_contraction` and `proposition_3_reduced_contraction_explicit` formalize the repaired contraction under $\varepsilon_0 \le \frac{1}{2(M + \tau K_0)}$ and $\varepsilon_0 \tau \ell K_1 < 1$ (using $K_2 = M + \tau K_0$ and $\ell \ge 2\tau K_0$, handling $K_0 = 0$ cleanly in `exists_opOq_invariance_threshold`).

### 9. Notation Typos in Section 4.3 (`vn_fm_jmj_arch.tex:2149, 2181, 2254`)

- **Source text**: Line 2149 writes $\mathbf{C}^{0,\ell}([0, 1/2])$ instead of $\mathbf{C}^{0,\ell}_0([0, 1/2])$; line 2181 writes $\mathbf{d}(\mathbb{O}_{x_0,q}(\mathbf{f}_n) - \mathbf{f}_n))$ instead of $\mathbf{d}(\mathbb{O}_{x_0,q}(\mathbf{f}_n), \mathbf{f}_n)$; line 2254 writes $[-1 + \varepsilon x_0(0) - 1/2, 0]$ for the domain of $x_{1/2}$ instead of $[-2, 0]$ (as in Section 3.1, line 771, and needed for subsequent steps).
- **Formalization note**: Section 4.3 (`OrbitApproximation.lean`) uses $\mathbf{C}^{0,\ell}_0([0, 1/2])$, metric distance `dist`, and `[-2, 0]` (`approxHalfStep_continuousOn`, `approxHalfStep_lipschitz`, `approxHalfStep_dist_exact_le`).
