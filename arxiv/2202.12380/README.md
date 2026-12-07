# Fast Matching Pursuit with Multi-Gabor Dictionaries (`arXiv:2202.12380v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, theorems, propositions, and proofs
of Zdeněk Průša, Nicki Holighaus, and Peter Balazs, *Fast Matching Pursuit with Multi-Gabor
Dictionaries* (`arXiv:2202.12380v1`, ACM Transactions on Mathematical Software 47(3), Article 24,
2021/2022).

## Formalization Notes

This file records four mathematical statement or formula discrepancies encountered when formalizing
Zdeněk Průša, Nicki Holighaus, and Peter Balazs, *Fast Matching Pursuit with Multi-Gabor
Dictionaries*, `arXiv:2202.12380v1` (2022), together with compiling Lean counterexamples on genuine
normalized discrete Gabor dictionaries and the corresponding sharp amended statements.

---

### 1. Non-Strict Inequality at Zero Residual in Theorem 2 (`main.tex`, `thm:Resdecrease2`, lines 773–775)

- **Source location**: `main.tex`, Theorem 2
  (, equation at line 774), in `arXiv:2202.12380v1`.
- **Printed statement**: Under the hypotheses of Theorem 2, the residual satisfies the strict
  inequality
  $$\|\mathbf{r}_{k+1}\|_2^2 < (1 - \varepsilon (1 + \delta)^{-2} \lambda_{\min}) \|\mathbf{r}_k\|_2^2, \quad \text{for all } k \ge 0.$$
- **Note**: Even when the input signal $\mathbf{x} \neq \mathbf{0}$ is nonzero, matching
  pursuit on a spanning normalized Gabor dictionary can achieve exact recovery
  $\mathbf{r}_{k_0} = \mathbf{0}$ at a finite step $k_0 \ge 1$ (for instance, at $k_0 = 1$ whenever
  $\mathbf{x}$ is scalar-proportional to one of the dictionary atoms). At $k = k_0$, both
  $\mathbf{r}_k$ and $\mathbf{r}_{k+1}$ vanish, so both sides equal $0$ and strict inequality `<`
  cannot hold for all $k \ge 0$. Note also that Appendix A.2 (`appendix.tex`, lines 105–108) proves
  non-strict `≤` in its main display.
- **Lean counterexample**: `Papers.arxiv_2202_12380.erratum_thm2_strict_at_zero_residual`
  (`Papers/arxiv_2202_12380/ExamplesAndErrata.lean`) constructs the normalized Gabor dictionary
  `gaborStd2` ($L = 2, a = 1, M = 1$, unit window $\mathbf{g} = (1, 0)$) spanning $\mathbb{C}^2$
  with $\lambda_{\min} \ge 1/2$, nonzero unit signal $\mathbf{x} = (1, 0)$, and valid parameters
  $\epsilon = 1/2$, $\delta = 1/10$, $\varepsilon = 1/10$, verifying all hypotheses of Theorem 2 and
  showing $\mathbf{r}_1 = \mathbf{0}$ so that strict `<` fails at $k = 1$.
- **Formalized statement**: `Papers.arxiv_2202_12380.resetCdmp_residual_decrease_le` proves
  non-strict `≤` unconditionally for all $k \ge 0$, and
  `Papers.arxiv_2202_12380.resetCdmp_residual_decrease_lt` /
  `Papers.arxiv_2202_12380.resetCdmp_residual_decrease_printed_lt` prove strict `<` whenever
  $\mathbf{r}_k \neq \mathbf{0}$ (`Papers/arxiv_2202_12380/Convergence.lean`).

---

### 2. Sign-Flipped Exponent in Intermediate Decay Estimate (`appendix.tex`, `eq:exponentialEst`, line 114, and `main.tex`, `eq:crit1`, line 770)

- **Source location**: `appendix.tex`, Proof of Theorem 2,
  equation  (lines 111–118), paired with the second condition of
   in `main.tex` (line 770), in
  `arXiv:2202.12380v1`.
- **Printed statement**: Equation `\eqref{eq:exponentialEst}` writes
  $$\|\mathbf{r}_k\|_2 \le \bigl(1 - \varepsilon (1 + \delta)^{-2} \lambda_{\min}\bigr)^{\frac{k^{\mathrm{out}} - k}{2}} \|\mathbf{r}^{\mathrm{out}}\|_2 \le \bigl(1 - \varepsilon (1 + \delta)^{-2} \lambda_{\min}\bigr)^{k / 2} \|\mathbf{x}\|_2.$$
- **Note**: Because $q := 1 - \varepsilon (1 + \delta)^{-2} \lambda_{\min} \in (0, 1)$ and
  $k \ge k^{\mathrm{out}}$, the exponent $(k^{\mathrm{out}} - k)/2$ is non-positive, so
  $q^{(k^{\mathrm{out}} - k)/2} \ge 1$ grows rather than decays with $k - k^{\mathrm{out}}$. While
  the first inequality $\|\mathbf{r}_k\|_2 \le q^{(k^{\mathrm{out}} - k)/2} \|\mathbf{r}^{\mathrm{out}}\|_2$
  holds trivially (since $\|\mathbf{r}_k\|_2 \le q^{(k - k^{\mathrm{out}})/2} \|\mathbf{r}^{\mathrm{out}}\|_2 \le \|\mathbf{r}^{\mathrm{out}}\|_2 \le q^{(k^{\mathrm{out}} - k)/2} \|\mathbf{r}^{\mathrm{out}}\|_2$),
  the second chained inequality
  $q^{(k^{\mathrm{out}} - k)/2} \|\mathbf{r}^{\mathrm{out}}\|_2 \le q^{k/2} \|\mathbf{x}\|_2$ fails
  already for $k^{\mathrm{out}} = 0$, $k = 1$, and $\mathbf{r}^{\mathrm{out}} = \mathbf{x} \neq \mathbf{0}$
  ($q^{-1/2} > q^{1/2}$). Notably, because `eq:crit1` (`main.tex:770`) uses the same negative
  exponent $(k^{\mathrm{out}} - k)/2$, its threshold is *larger* (hence triggers resets at least as
  early) than the intended positive-exponent threshold $(k - k^{\mathrm{out}})/2$, so Theorem 2's
  conclusion remains valid under both the tight positive-exponent criterion and the printed
  criterion once the `r_k ≠ 0` guard from Item 1 is accounted for.
- **Lean counterexample**: `Papers.arxiv_2202_12380.erratum_appendix_exp_sign`
  (`Papers/arxiv_2202_12380/ExamplesAndErrata.lean`) refutes
  $q^{(0 - 1)/2} \cdot 1 \le q^{1/2} \cdot 1$ for every $0 < q < 1$.
- **Formalized statement**: `Papers.arxiv_2202_12380.ResetCdmpInv` and
  `Papers.arxiv_2202_12380.resetCdmp_residual_rel_bound` prove the sharp relative decay bound
  $\|\mathbf{r}_k\|_2^2 \le q^{k - k^{\mathrm{out}}} \|\mathbf{r}^{\mathrm{out}}\|_2^2 \le q^k \|\mathbf{x}\|_2^2$
  under the tight positive-exponent reset condition `resetCritTight`, and
  `Papers.arxiv_2202_12380.resetCritTight_imp_resetCritPrinted` /
  `Papers.arxiv_2202_12380.resetCdmp_residual_exp_bound_printed` deduce the same global decay
  bound under the printed reset condition `resetCritPrinted`
  (`Papers/arxiv_2202_12380/Convergence.lean`).

---

### 3. Missing Conjugation on $\langle \mathbf{d}, \overline{\mathbf{d}} \rangle$ in Conjugate-Pair Coefficient Formula (`main.tex`, `eq:dualatprod`, lines 1018–1024)

- **Source location**: `main.tex`, Section 5, equation
   (lines 1018–1024), citing Gribonval, *Fast Matching Pursuit with a
  Multiscale Dictionary of Gaussian Chirps*, IEEE Trans. Signal Process. 49(5), 2001, Appendix B
  (`\cite[Appendix B]{gr01}`), in `arXiv:2202.12380v1`.
- **Printed statement**: Using the paper's inner product convention
  $\langle \mathbf{u}, \mathbf{v} \rangle = \mathbf{v}^\ast \mathbf{u}$ (linear in the first
  argument, conjugate-linear in the second; `main.tex`, lines 205–208), the optimal complex coefficient
  $\widetilde{c}$ for projecting a real residual $\mathbf{r}_k \in \mathbb{R}^L$ onto a conjugate
  pair of unit-norm atoms $\mathbf{d}, \overline{\mathbf{d}}$ is written as
  $$\widetilde{c} = \frac{\langle \mathbf{r}_k, \mathbf{d} \rangle - \langle \mathbf{d}, \overline{\mathbf{d}} \rangle \overline{\langle \mathbf{r}_k, \mathbf{d} \rangle}}{1 - |\langle \mathbf{d}, \overline{\mathbf{d}} \rangle|^2}.$$
- **Note**: Expanding the orthogonality condition
  $\langle \mathbf{r}_k - (\widetilde{c}\,\mathbf{d} + \overline{\widetilde{c}}\,\overline{\mathbf{d}}), \mathbf{d} \rangle = 0$
  under $\langle \mathbf{u}, \mathbf{v} \rangle = \mathbf{v}^\ast \mathbf{u}$ and $\|\mathbf{d}\|_2 = 1$
  gives
  $$\widetilde{c} + \overline{\widetilde{c}} \langle \overline{\mathbf{d}}, \mathbf{d} \rangle = \langle \mathbf{r}_k, \mathbf{d} \rangle.$$
  Solving this $2 \times 2$ system yields $\langle \overline{\mathbf{d}}, \mathbf{d} \rangle = \overline{\langle \mathbf{d}, \overline{\mathbf{d}} \rangle}$
  (rather than $\langle \mathbf{d}, \overline{\mathbf{d}} \rangle$) multiplying
  $\overline{\langle \mathbf{r}_k, \mathbf{d} \rangle}$ in the numerator. Because
  $\langle \mathbf{d}, \overline{\mathbf{d}} \rangle = \sum_l d(l)^2$ is symmetric rather than
  Hermitian, $\mathrm{Im}\,\langle \mathbf{d}, \overline{\mathbf{d}} \rangle$ can be nonzero
  whenever the real Gabor window is not symmetric around the atom's center, causing the printed
  formula to violate orthogonality and even *increase* the residual norm. (Meanwhile, the companion
  energy-decrease formula `eq:projenfaster` at `main.tex:1026–1041` has the exact signs corresponding
  to the repaired coefficient $\widetilde{c}$.)
- **Lean counterexample**: `Papers.arxiv_2202_12380.erratum_dualatprod_conjugation`
  (`Papers/arxiv_2202_12380/ExamplesAndErrata.lean`) instantiates a normalized length-8 Gabor atom
  `asymGaborAtom8` ($L = 8, a = 1, M = 8, m = 1, n = 0$) with the unit-norm two-tap real window
  $\mathbf{g} = (2^{-1/2}, 2^{-1/2}, 0, \dots, 0) \in \mathbb{R}^8$ and real unit signal
  $\mathbf{r} = (0, 1, 0, \dots, 0)$. The printed formula `conjPairCoeffPrinted` gives
  $\widetilde{c}_{\mathrm{printed}} = 1 - 2\mathrm{i}$, which fails orthogonality and increases the
  squared residual norm from $\|\mathbf{r}\|_2^2 = 1$ to $6$, whereas the amended formula
  `conjPairCoeff` gives $\widetilde{c} = -\mathrm{i}$ with exact zero residual and energy decrease $1$.
- **Formalized statement**: `Papers.arxiv_2202_12380.conjPairCoeff`,
  `Papers.arxiv_2202_12380.conjPairProj_inner_atom_eq_zero`,
  `Papers.arxiv_2202_12380.conjPairProj_inner_conj_eq_zero`,
  `Papers.arxiv_2202_12380.conjPairProj_energy_decrease`, and
  `Papers.arxiv_2202_12380.conjPairProj_optimal` prove exact orthogonality, the verbatim energy
  identity `eq:projenfaster`, and least-squares optimality over all complex coefficients
  (`Papers/arxiv_2202_12380/RealSignals.lean`).

---

### 4. Worst-Case Bottom-Up Comparison Count in Partial Tournament Tree (`main.tex`, Section 5.1, lines 1092–1093)

- **Source location**: `main.tex`, Section 5.1
  (, lines 1092–1096 and Figure 3 ), in `arXiv:2202.12380v1`.
- **Printed statement**: For an array of length $L$ organized in a binary tournament tree of depth
  $d$, the text states (lines 1092–1093): *"When $Q$ consecutive elements from the array are
  modified, the bottom up tree update requires additional $Q + d$ comparisons in the worst case."*
- **Note**: Modifying a contiguous interval $[a, a + Q - 1]$ of $Q \ge 2$ leaves updates
  $\lfloor (a + Q - 1)/2^k \rfloor - \lfloor a / 2^k \rfloor + 1$ internal nodes at level $k$
  ($1 \le k \le d$), with one pairwise comparison per affected internal node. When the $Q$
  consecutive leaves straddle a $2^d$-aligned boundary (for example, $Q = 2$ at indices $a = 7$ and
  $8$ in a depth $d = 3$ tree), $2$ internal nodes are updated at *every* level $k = 1, \dots, d$,
  requiring $2d$ comparisons rather than $Q + d$. (In Figure 3, `ttree_structure2.pdf`, the shaded
  10-element example $a = 7\dots 16$ at depth $d = 3$ touches $6 + 4 + 3 = 13 = 10 + 3$ internal
  nodes—matching `tournamentUpdateCost_fig_example`—whereas for $Q = 2, d = 3, a = 7$ straddling
  $7 \mid 8$ the bottom-up update touches $2 + 2 + 2 = 6 > 2 + 3 = 5$ internal nodes, and for
  $Q = 10, d = 4, a = 7$ it touches $6 + 4 + 3 + 2 = 15 > 10 + 4 = 14$ internal nodes.)
- **Lean counterexample**: `Papers.arxiv_2202_12380.erratum_tournament_update_bound`
  (`Papers/arxiv_2202_12380/ExamplesAndErrata.lean`) proves
  `tournamentUpdateCost 3 7 2 = 6` and `2 + 3 < tournamentUpdateCost 3 7 2`.
- **Formalized statement**: `Papers.arxiv_2202_12380.tournamentUpdateCost_eq_depth_of_one` proves the
  exact count $d$ for $Q = 1$, `Papers.arxiv_2202_12380.tournamentUpdateCost_le` proves the sharp
  general upper bound $Q - 2 + 2d$ for all $Q \ge 2$ and $d \ge 0$, and
  `Papers.arxiv_2202_12380.tournamentUpdateCost_two_tight` proves that $Q - 2 + 2d = 2d$ is
  attained at $Q = 2, a = 2^d - 1$ (`Papers/arxiv_2202_12380/RealSignals.lean`).

## Source & Attribution

- **Title**: *Fast Matching Pursuit with Multi-Gabor Dictionaries*
- **Author(s)**: Zdeněk Průša, Nicki Holighaus, Peter Balazs
- **Copyright**: `\copyrightyear{2020}` (Copyright © 2020–2022 the author(s), retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2202.12380 (`arXiv:2202.12380v1`); DOI: https://doi.org/10.1145/3447958; ACM Trans. Math. Softw. 47(3), Art. 24 (arXiv math.NA, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, structural identities, and convergence theorems in
Sections 2–5 and Appendix A of `arXiv:2202.12380v1` are formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
unproved conjectures:

- **Formalized sections**: Section 2 (Preliminaries: discrete Gabor and multi-Gabor dictionaries,
  synthesis/analysis/Gram operators, exact Coefficient-Domain Matching Pursuit, Algorithm 1),
  Section 3 & Appendix A (truncated Gram matrix, approximate CDMP with and without resets,
  Algorithm 2, Theorem 1, Theorem 2, Corollary 3), Section 4 (twisted-convolution Gram kernel for a
  single Gabor dictionary, periodicity, symmetries, locality, common-grid cross-kernels for
  multi-Gabor dictionaries, compatible-grid subsampling, Algorithm 3, and the two-dictionary grid
  example in Figure 2), and Section 5 (conjugate-symmetric reduced Gabor synthesis for real signals,
  orthogonal projection onto conjugate atom pairs, kernel extraction, split residual updates, and
  partial tournament-tree maximum tracking in Section 5.1 / Figure 3).
- **Non-mathematical sections outside scope**: Section 6 (*Comparison with MPTK*, empirical timing
  and audio/noise approximation plots) and Section 7 (*Using the C module*, LTFAT MATLAB/Octave/C
  calling conventions).
- **Source discrepancies**: Four minor statement or formula discrepancies in `arXiv:2202.12380v1`
  (non-strict vs. strict inequality at zero residual in Theorem 2, sign-flipped exponent in
  `eq:exponentialEst`, missing conjugation on `⟨d, d̄⟩` in `eq:dualatprod`, and the worst-case
  bottom-up comparison bound `Q - 2 + 2d` vs. `Q + d` in Section 5.1) are documented in
  `## Formalization Notes` with compiling counterexamples and amended theorems in `ExamplesAndErrata.lean`,
  `Convergence.lean`, and `RealSignals.lean`.

## Inner-Product Convention

The paper defines the complex inner product on $\mathbb{C}^L$ as
$\langle \mathbf{x}, \mathbf{y} \rangle_{\mathrm{paper}} = \mathbf{y}^\ast \mathbf{x} = \sum_{l=0}^{L-1} x(l)\,\overline{y(l)}$
(linear in the first argument), whereas Mathlib's `InnerProductSpace ℂ` uses
`⟪y, x⟫_ℂ = ∑ l, conj (y l) * x l` (conjugate-linear in the first argument, linear in the second).
Accordingly, $\langle \mathbf{x}, \mathbf{y} \rangle_{\mathrm{paper}} = \langle \mathbf{y}, \mathbf{x} \rangle_{\mathbb{C}}$
throughout: the analysis operator satisfies $(\mathbf{D}^\ast \mathbf{x})(p) = \langle \mathbf{d}_p, \mathbf{x} \rangle_{\mathbb{C}} = \text{`TauCeti.analysisMap ℂ d x p`}$,
and the Gram matrix satisfies $\mathbf{G}(i, j) = (\mathbf{D}^\ast \mathbf{D})(i, j) = \langle \mathbf{d}_j, \mathbf{d}_i \rangle_{\mathrm{paper}} = \langle \mathbf{d}_i, \mathbf{d}_j \rangle_{\mathbb{C}} = \text{`Matrix.gram ℂ d i j`}$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.2: Normalized dictionaries, Gramian, exact CDMP (`alg:CDmp`, `eq:update`, `eq:residualequivalence`) | `Papers/arxiv_2202_12380/Defs.lean` | `IsNormalizedDict`, `trueResidual`, `CdmpState`, `cdmpStep`, `cdmpSeq_coeffRes_eq`, `cdmpSeq_errEst_eq` |
| Sec. 3: Truncated Gramian `G_ε` (`eq:truncgram`), approximate CDMP (`eq:approxResDef`), `λ_min` | `Papers/arxiv_2202_12380/Defs.lean` | `hardThresholdGram`, `approxCdmpSeq`, `approxCdmpSeq_norm_inner_sub_coeffRes_le`, `dictLambdaMin`, `dictLambdaMin_pos_of_span_eq_top` |
| Sec. 3 & App. A.1: Theorem 1 (`thm:Resdecrease`, `eq:crit1a`) | `Papers/arxiv_2202_12380/Convergence.lean` | `singleStep_norm_sub_sq_le`, `approx_cdmp_residual_decrease` |
| Sec. 3 & App. A.2: Algorithm 2 (`alg:appCDMPwReinit`) and Theorem 2 (`thm:Resdecrease2`, `eq:crit1`) | `Papers/arxiv_2202_12380/Convergence.lean` | `ResetCdmpState`, `resetCdmpSeq`, `decayFactor`, `resetCdmp_residual_decrease_le`, `resetCdmp_residual_decrease_lt`, `resetCdmp_residual_decrease_printed_lt`, `resetCdmp_residual_exp_bound` |
| Sec. 3 & App. A.3: Corollary 3 (`cor:convergence`, `eq:crit3`) | `Papers/arxiv_2202_12380/Convergence.lean` | `alg2OuterSeq`, `resetCdmp_error_le_tol_of_gt`, `alg2_terminates_with_error_bound` |
| Sec. 2.1 & Sec. 4.1: Single Gabor dictionary (`eq:gabdict`), twisted-convolution Gram kernel (`eq:GramKern`, `eq:hkj`, `eq:fastkernupdate`), periodicity, symmetries, support locality | `Papers/arxiv_2202_12380/GaborDictionary.lean` | `gaborAtom`, `gaborDict`, `gaborDict_redundancy`, `gaborKernel`, `gabor_gram_eq_twisted_kernel`, `gabor_gram_eq_modKernel`, `gabor_fast_residual_update_eq`, `gaborModFactor_periodic`, `gaborKernel_neg_freq`, `gaborKernel_neg_time_of_even`, `gaborKernel_eq_zero_of_window_support` |
| Sec. 2.1 & Sec. 4.2: Multi-Gabor dictionaries, common-grid cross-kernels, compatible grids, Algorithm 3 (`alg:resupdate`), `fig:update` | `Papers/arxiv_2202_12380/MultiGabor.lean` | `GaborSubdict`, `multiGaborDict`, `crossGram`, `crossKernel`, `crossGram_eq_twisted_crossKernel`, `IsGridCompatible`, `crossGram_eq_twisted_crossKernel_of_compatible`, `multiGaborFastResidualUpdate_eq_cdmpMatrixStep_coeffRes`, `example_two_gabor_compatible` |
| Sec. 5 & Sec. 5.1: Real-signal synthesis (`eq:idgtreal`), conjugate-pair projection (`eq:dualatprod`, `eq:projenfaster`), tournament tree (`fig:ttree`) | `Papers/arxiv_2202_12380/RealSignals.lean` | `reducedGaborSynthesis_eq_full_synthesis`, `conjPairCoeff`, `conjPairEnergyDecrease`, `conjPairProj_energy_decrease`, `conjPairProj_optimal`, `gabor_conjPair_residual_update_apply`, `tournament_top_search_correct_and_cost`, `tournamentUpdateCost_le`, `tournamentUpdateCost_two_tight` |
| Joint non-vacuity witness & source-discrepancy counterexamples | `Papers/arxiv_2202_12380/ExamplesAndErrata.lean` | `witnessMultiGabor_joint_nonvacuity`, `erratum_thm2_strict_at_zero_residual`, `erratum_appendix_exp_sign`, `erratum_dualatprod_conjugation`, `erratum_tournament_update_bound` |
