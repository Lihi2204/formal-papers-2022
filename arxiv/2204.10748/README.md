# Large Population Limit of the Spectrum of Killed Birth-and-Death Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J.-R. Chazottes, P. Collet, and S. Méléard,
*Large population limit of the spectrum of killed birth-and-death processes*
(`arXiv:2204.10748v1`, published in *Journal of Functional Analysis*, 2023,
DOI `10.1016/j.jfa.2023.110092`).

All declarations live in `namespace Papers.arxiv_2204_10748` and are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no additional axioms or unproved hypotheses.

## Source & Attribution

- **Title**: *Large population limit of the spectrum of killed birth-and-death processes*
- **Author(s)**: J. -R. Chazottes, P. Collet, S. Méléard
- **Copyright**: Copyright © 2023 J. -R. Chazottes, P. Collet, S. Méléard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10748 (`arXiv:2204.10748v1`); DOI: https://doi.org/10.1016/j.jfa.2023.110092; Journal of Functional Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Under the standing assumptions of Section 2 (`BirthDeathRates`), the killed
birth-and-death generator $L_K$ on $\ell^2(\pi^{(K)})$ is unitarily equivalent
to the self-adjoint tridiagonal Jacobi operator $\mathcal{L}_K$ on
$\ell^2(\mathbb{Z}_{>0})$ with compact resolvent and strictly increasing simple
eigenvalues $0 < \rho_0^{(K)} < \rho_1^{(K)} < \cdots \to +\infty$. Defining
the two limiting arithmetic progressions
$$S_1 = \{ k (d'(x_*) - b'(x_*)) : k \in \mathbb{Z}_{\ge 0} \}, \qquad
  S_2 = \{ k (b'(0) - d'(0)) : k \in \mathbb{Z}_{>0} \}$$
and ordering their multiset union as $0 = \eta_0 \le \eta_1 \le \eta_2 \le \cdots$
(`BirthDeathRates.etaSeq`), the formalization establishes the spectral
theorems, propositions, lemmas, and corollaries in the compiled LaTeX source
(`spectre1d-21-avril-2022.tex`,
`arXiv:2204.10748v1`), subject to the truncated convergence formulations of
Lemmas 4.3 and 4.4 (lines 979–1083)
and the five repaired auxiliary statements documented in
[Formalization Notes](#formalization-notes), including:

- **Theorem 1.2** (`BirthDeathRates.tendsto_rhoSeq_etaSeq`,
  `BirthDeathRates.tendsto_opLK_eigenvalue`): pointwise convergence
  $\lim_{K \to +\infty} \rho_j^{(K)} = \eta_j$ for every $j \in \mathbb{N}$
  (proving the base case $\lim_{K \to +\infty} \rho_0^{(K)} = 0$ directly from
  the harmonic quasi-mode at $0 \in S_1$ without external citations).
- **Corollary 1.3** (`BirthDeathRates.tendsto_spectralGap`,
  `BirthDeathRates.tendsto_spectralGap_eq_min_rates`): convergence of the
  spectral gap $\rho_1^{(K)} - \rho_0^{(K)} \to \min\{b'(0) - d'(0),\, d'(x_*) - b'(x_*)\}$,
  instantiated on the logistic model (`logisticRates_tendsto_spectralGap`,
  `logisticRates_etaSeq_double`) and the cubic death-rate model
  (`cubicRates_tendsto_spectralGap`).
- **Killed semigroup & $Q$-process relaxation** (Section 1.3–1.4): strict
  positivity and monotonicity of the ground state $\psi_0^{(K)}$, the
  quasi-stationary distribution $\nu^{(K)}$, positivity preservation
  (`killedSemigroupOp_nonneg`), sub-Markovianity
  (`killedSemigroupOp_constOnePi_le`), conditional Jensen inequality
  (`killedSemigroupOp_jensen`), the killed CTMC $Q$-matrix (`killedBDQMatrix`),
  Feller non-explosion (`ae_jumpSeqExplosionTime_eq_top`), detailed balance
  (`transProb_detailedBalance`), the sample-path killed semigroup on
  $\ell^\infty$ (`killedSemigroupLinfty`, `norm_killedSemigroupLinfty_le`,
  `killedSemigroupLinfty_add`), its unique extension to the $C_0$-contraction
  semigroup $(S_t^{(K)})_{t \ge 0}$ on $L^2(\nu^{(K)})$ (`killedSemigroupQsd`,
  `norm_killedSemigroupQsd_le`, `killedSemigroupQsd_linftyToQsd`,
  `proposition_one`), relaxation to $\nu^{(K)}$ (`relaxation_to_qsd`), and
  $Q$-process relaxation and correlation decay (`qProcess_relaxation`,
  `qProcess_correlation_decay`, `qProcessProb_correlation_decay`).
- **Limiting operators**: spectral theory of the supercritical branching
  operator $\mathcal{M}_0$ via orthogonal polynomials (`BranchingOperator`,
  `BranchingLimit`: Theorem 7.1 and Proposition 3.4),
  and of the rescaled harmonic oscillator $\mathcal{H}_*$ and Ornstein–Uhlenbeck
  conjugacy (`HarmonicOperator`, `HarmonicDiscretization`, `HarmonicLimit`:
  Lemmas 3.1, 3.2, Remark 3.1, and
  Proposition 3.3).
- **Eigenvector localization, compactness, quasi-modes & spectral accumulation**:
  discrete maximum principles (`MaximumPrinciple`), abstract spectral
  approximation and Fréchet–Kolmogorov–Riesz compactness (`QuasiEigenmodes`),
  discrete Dirichlet form and modified Sobolev inequality (`DiscreteDirichlet`),
  tail exponential decay (`EigenvectorDecay`, Theorem 4.2),
  middle-zone tunneling decay and KFR tail/regularity estimates
  (`CompactnessBounds`: Proposition 4.1, Lemmas 6.2,
  6.3), quasi-modes and upper eigenvalue bounds (`QuasiModes`:
  Propositions 4.6, 4.7, Corollary
  3.6), left/right truncated eigenvector convergence
  (`EigenvectorConvergence`: Lemmas 4.3 and
  4.4 for `truncLe`/`truncLt` and `truncGe`, decomposition
  Proposition 4.5, and $G \subseteq S_1 \cup S_2$), and asymptotic
  multiplicity / untruncated simple-eigenvalue eigenvector convergence
  (`SpectralConvergence`: Theorems 3.5 and 3.7).

Truncated eigenvector convergence clarifications for Lemmas 4.3
and 4.4 and five mathematical discrepancies in auxiliary
statements of the source preprint, together with compiling counterexamples and
sharp repairs, are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv-2204.10748.lean` | Umbrella re-exporting all 21 modules below |
| `Papers/arxiv-2204.10748/Defs.lean` | Standing assumptions (`BirthDeathRates`, Sec. 2), rates $\lambda_n^{(K)}, \mu_n^{(K)}$, $\pi^{(K)}$, $V_n(K)$, $S_1$, $S_2$, $\eta_j$ |
| `Papers/arxiv-2204.10748/MaximumPrinciple.lean` | Sec. 7 (`locmax`, `principe`, `pouet`) + counterexamples & sharp repairs |
| `Papers/arxiv-2204.10748/QuasiEigenmodes.lean` | Appendix A (`yaspectre`, `approxvp` + local-gap variant) and Sec. 5.1 (`KFR`) |
| `Papers/arxiv-2204.10748/Models.lean` | Concrete `BirthDeathRates` instances: logistic (`logisticRates`) and cubic (`cubicRates`) |
| `Papers/arxiv-2204.10748/DiscreteJacobi.lean` | Core $c_{00}$, formal operators `formalLK`/`formalLKB`, essential self-adjointness of $\mathcal{L}_K$ (`calLK`) |
| `Papers/arxiv-2204.10748/DiscreteDirichlet.lean` | Sec. 5.2 (`borneVn`, repaired `diri` + counterexample, `sobmodif`) |
| `Papers/arxiv-2204.10748/BranchingOperator.lean` | Supercritical branching operator $\mathcal{M}_0$ (`opM0`), orthogonal polynomials `orthoPolyM0`, eigenfunctions |
| `Papers/arxiv-2204.10748/BranchingLimit.lean` | Sec. 6 (`specdeux`: Hilbert basis, discreteness, simplicity) & Sec. 3.1 (`convM0`) |
| `Papers/arxiv-2204.10748/HarmonicOperator.lean` | Rescaled harmonic oscillator $\mathcal{H}_*$ (`opHO`), Hermite eigenbasis, OU conjugacy (`rem:OUHO`), weak-eigenvalue criterion |
| `Papers/arxiv-2204.10748/HarmonicDiscretization.lean` | Discretization maps $Q_K, P_K$ (`embedQ`, `projP`), Lemmas `isometry` and `isomQP`, discrete tail bounds |
| `Papers/arxiv-2204.10748/HarmonicLimit.lean` | Sec. 3.1 (`convS`: strong $L^2(\mathbb{R})$ convergence $\mathscr{L}_K f \to \mathcal{H}_* f$) |
| `Papers/arxiv-2204.10748/DiscreteSpectrum.lean` | Compact resolvent of $\mathcal{L}_K$ and $L_K$, simple eigenvalues `rhoSeq`, orthonormal eigenbases `phiBasis`/`psiBasis`, unitary `piSqrtEquiv` |
| `Papers/arxiv-2204.10748/GroundStatePositivity.lean` | Strict positivity & monotonicity of $\phi_0^{(K)}, \psi_0^{(K)}$, QSD $\nu^{(K)}$, spectral killed semigroup $(S_t^{(K)})$ on $L^2(\pi^{(K)})$, relaxation |
| `Papers/arxiv-2204.10748/KilledSemigroup.lean` | Positivity, Jensen inequality, weighted equivalence `qsdEquivPi`, and $C_0$-contraction semigroup `killedSemigroupQsd` on $L^2(\nu^{(K)})$ (Prop. L311) |
| `Papers/arxiv-2204.10748/KilledCTMC.lean` | Killed CTMC $Q$-matrix, Feller non-explosion, detailed balance, sample-path semigroup `killedSemigroupLinfty` on $\ell^\infty$, and unique $L^2(\nu^{(K)})$ extension (Prop. L311) |
| `Papers/arxiv-2204.10748/QProcess.lean` | $Q$-process measure $\mathfrak{m}^{(K)}$, semigroup $(R_t^{(K)})$, relaxation & correlation decay (Prop. L436) + L444 counterexample |
| `Papers/arxiv-2204.10748/EigenvectorDecay.lean` | Cutoffs $n_\ell(K), n_r(K)$ and tail exponential decay / sign constancy (Thm. `thm-eig`) |
| `Papers/arxiv-2204.10748/CompactnessBounds.lean` | Middle-zone tunneling decay (Prop. `strucvp`), uniform tail decay (Lemma `unifint` + counterexample), $L^2$-equicontinuity (Lemma `regu`) |
| `Papers/arxiv-2204.10748/QuasiModes.lean` | Accumulation set $G$, quasi-modes (`prop-quasi-S2`, `prop-quasi-S1`), $\rho_0^{(K)} \to 0$, uniform upper bounds (Cor. `cfini`) |
| `Papers/arxiv-2204.10748/EigenvectorConvergence.lean` | Zone truncations, truncated Lemmas `convergenceS2` and `convergenceS1`, decomposition Prop. `decoupe`, and $G \subseteq S_1 \cup S_2$ |
| `Papers/arxiv-2204.10748/SpectralConvergence.lean` | Finite-multiplicity bound, Thm. `liminf` ($S_1 \cup S_2 \subseteq G$), Thm. `prsquelafin`, Thm. `main-theorem`, Cor. `trou`, model applications |

## Formalization Notes

### Scope Clarifications (Lemmas 4.3 and 4.4)

1. **Truncated eigenvector convergence in Lemmas 4.3 and 4.4 (Section 4, lines 979–1083)**
   - **Statement vs. proof**: The literal conclusion of Lemma 4.3 (line 995)
     writes $\lim_{\ell \to \infty} \phi^{(K_{p_\ell})} = \phi_*$ in $\ell^2$, and the literal
     conclusion of Lemma 4.4 (line 1040) writes
     $\lim_{\ell \to \infty} Q_{K_{p_\ell}} \phi^{(K_{p_\ell})} / \|Q_{K_{p_\ell}} \phi^{(K_{p_\ell})}\|_{L^2} = \psi_*$
     in $L^2(\mathbb{R})$. However, the paper's own proofs (lines 1005–1021 and 1045–1083)
     normalize and pass to the limit strictly along the zone-truncated sequences
     $\phi^{(K_{p_\ell})} \mathbf{1}_{\{\cdot \le n_\ell(K_{p_\ell})\}}$ and
     $\phi^{(K_{p_\ell})} \mathbf{1}_{\{\cdot \ge n_r(K_{p_\ell})\}}$, and Proposition
     4.5 (lines 1087–1105) invokes only those truncated conclusions. Indeed, when
     $\rho_* \in S_1 \cap S_2$, any opposite-zone $\ell^2$-mass escapes to $+\infty$ (or $-\infty$
     under $Q_K$), so it converges weakly to $0$ without converging in norm unless it vanishes.
     Accordingly, `BirthDeathRates.convergenceS2` (and `convergenceS2_of_truncLt_pos`) and
     `BirthDeathRates.convergenceS1` in `Papers/arxiv-2204.10748/EigenvectorConvergence.lean`
     formalize the truncated convergence matching the proofs and Proposition 4.5,
     while `BirthDeathRates.prsquelafin_symmDiff_setS2` and
     `BirthDeathRates.prsquelafin_symmDiff_setS1` in `Papers/arxiv-2204.10748/SpectralConvergence.lean`
     establish full untruncated convergence whenever $\rho_* \in S_2 \triangle S_1$.

### Auxiliary Source-Statement Repairs

The following five discrepancies were identified in the compiled LaTeX source
`spectre1d-21-avril-2022.tex` (`arXiv:2204.10748v1`)
under the paper's standing assumptions. Each entry cites the exact compiled
location, includes a machine-checked counterexample on genuine domain objects,
and identifies the proved sharp repair. None of these issues affects the main
spectral convergence theorem (`main-theorem`) or spectral gap corollary (`trou`).

1. **Unnormalized correlation decay for the $Q$-process (Section 1.4, Proposition, lines 436–447)**
   - **Discrepancy**: In lines 430–433, the invariant measure $\mathfrak{m}^{(K)}$
     is defined by $\mathfrak{m}^{(K)}(g) = \nu^{(K)}(\psi_0^{(K)} g) =
     \frac{\langle \psi_0^{(K)}, \psi_0^{(K)} g \rangle_{\pi^{(K)}}}{\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}}$.
     Because $\|\psi_0^{(K)}\|_{L^2(\pi^{(K)})} = 1$, its total mass is
     $\mathfrak{m}^{(K)}(\mathbf{1}) = \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}^{-1}$,
     which is not equal to $1$ in general. Consequently, the correlation
     inequality in lines 444–446 omits a factor of
     $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ multiplying
     $\int g_1\,\mathrm{d}\mathfrak{m}^{(K)} \int g_2\,\mathrm{d}\mathfrak{m}^{(K)}$.
   - **Counterexample**:
     `Papers.arxiv_2204_10748.logisticRates_qProcess_literal_line444_counterexample`
     in `Papers/arxiv-2204.10748/QProcess.lean` (logistic model $b(x) = 2x$,
     $d(x) = x(1 + x)$, $K = 1$, $g_1 = g_2 = \mathbf{1}$), where
     $\langle \psi_0^{(1)}, \mathbf{1} \rangle_{\pi^{(1)}} \in (0, 1)$, so the
     left-hand side of the literal formula is a strictly positive constant
     independent of $t > 0$, whereas the right-hand side decays exponentially
     to $0$ as $t \to +\infty$.
   - **Repair**: `BirthDeathRates.qProcess_correlation_decay` includes the exact
     factor $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ for
     $\mathfrak{m}^{(K)}$, and `BirthDeathRates.qProcessProb_correlation_decay`
     establishes the unit-factor bound for the normalized probability measure
     $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \mathfrak{m}^{(K)}$.

2. **Uniform radius $R(\varepsilon) = C/\varepsilon$ for all $\varepsilon \in (0, 1)$ and all $K$ in Lemma 6.2 (Section 6.1, lines 1425–1436)**
   - **Discrepancy**: Lemma 6.2 states that for every $C > 0$,
     every $K$, every $\phi \in \mathscr{F}_{C, K}$, and every
     $\varepsilon \in (0, 1)$, the tail integral satisfies
     $\int_{\{|x| > C/\varepsilon\}} |Q_K \phi(x)|^2\,\mathrm{d}x \le \varepsilon$.
     As reflected in its own proof (lines 1440 and 1484), the bound requires
     both $K \ge K_0$ and $R = C/\varepsilon \ge R_0$ (equivalently
     $\varepsilon \in (0, \varepsilon_0)$ with $\varepsilon_0 = \min\{1, C / R_0\}$).
   - **Counterexample**:
     `Papers.arxiv_2204_10748.BirthDeathRates.unifint_literal_counterexample`
     in `Papers/arxiv-2204.10748/CompactnessBounds.lean` shows that on the
     logistic model ($\lambda = 2$, $\mu = 1$, $x_* = 1$), for arbitrarily large
     $K = m^2$ ($m \ge 4$), with $C = 1$, $\varepsilon = 3/4 \in (0, 1)$, and
     $\phi = \delta_{m^2 + 2m} \in \mathscr{F}_{1, K}$, the support of
     $Q_K \phi$ lies strictly inside $\{|x| > 4/3 = C / \varepsilon\}$, yielding
     $\int_{\{|x| > C/\varepsilon\}} |Q_K \phi(x)|^2\,\mathrm{d}x = 1 > 3/4 = \varepsilon$.
   - **Repair**: `BirthDeathRates.exists_unifint_bound` establishes
     $\int_{\{|x| > R\}} |Q_K \phi(x)|^2\,\mathrm{d}x \le C / R$ for all
     $K \ge K_0$ and $R \ge R_0$; `BirthDeathRates.unifint_kfr_tail_large_K`
     gives $R(\varepsilon) = C / \varepsilon$ on $(0, \varepsilon_0)$ for
     $K \ge K_0$; and `BirthDeathRates.unifint_kfr_tail` supplies condition (i)
     of Theorem 6.1 for any diverging sequence $K_p \to \infty$.

3. **Extra boundary term in the discrete Dirichlet form identity (Section 6.2, Proposition 6.4, lines 1617–1647)**
   - **Discrepancy**: Proposition 6.4 includes an extra term
     $-\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}}\,\phi(1)^2$ on the
     right-hand side, originating from an omitted $n = 2$ term during the
     summation index shift in lines 1637–1642.
   - **Counterexample**:
     `Papers.arxiv_2204_10748.BirthDeathRates.diri_literal_counterexample` and
     `Papers.arxiv_2204_10748.logisticRates_diri_literal_counterexample` in
     `Papers/arxiv-2204.10748/DiscreteDirichlet.lean` evaluate both sides on the
     normalized compactly supported vector $\phi = e_1 \in \mathrm{Dom}(\mathcal{L}_K)$
     and show they differ by $\frac{1}{2}\sqrt{\lambda_1^{(K)} \mu_2^{(K)}} > 0$.
   - **Repair**: `BirthDeathRates.neg_inner_calLK_eq_dirichlet` and
     `BirthDeathRates.neg_inner_calLK_eq_dirichlet_of_real` establish the exact
     Dirichlet identity without the extra boundary term. Since the omitted term
     appeared with a negative sign, the stated upper bound of Proposition
     6.6 (lines 1676–1686) remains valid (`sobmodif_bound_paper`)
     and sharpens to `sobmodif_bound`.

4. **Sign of prohibited local minima in the discrete minimum principle (Section 8, Proposition 8.2, lines 1809–1820)**
   - **Discrepancy**: In the second part of Proposition 8.2, under
     $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \le 0$ with
     $\beta_n > \alpha_n + \alpha_{n-1}$, the text states that $(u_n)$ has no
     *positive* local minima in $\llbracket n_1 + 1, n_2 - 1 \rrbracket$. By sign
     reversal from the first part, the inequality rules out *negative* local
     minima, whereas strictly positive local minima can occur.
   - **Counterexample**:
     `Papers.arxiv_2204_10748.exists_pos_local_min_of_recurrence_nonpos` in
     `Papers/arxiv-2204.10748/MaximumPrinciple.lean` exhibits an explicit
     sequence satisfying all hypotheses of Proposition 8.2 with a
     strictly positive interior local minimum.
   - **Repair**: `no_neg_local_min_of_recurrence_nonpos` and
     `min_attained_on_boundary_of_recurrence_nonpos` establish the sharp local
     minimum principle for negative local minima.

5. **Omitted recurrence hypothesis for separated positive local minima (Section 8, Proposition 8.3, lines 1826–1835)**
   - **Discrepancy**: The final sentence of Proposition 8.3 asserts
     that a positive sequence $(u_n)$ cannot have two local minima separated by
     a distance greater than one, without specifying the recurrence inequality
     $\alpha_n u_{n+1} + \alpha_{n-1} u_{n-1} - \beta_n u_n \ge 0$.
   - **Counterexample**:
     `Papers.arxiv_2204_10748.exists_pos_two_local_minima_separated_of_recurrence_nonpos`
     in `Papers/arxiv-2204.10748/MaximumPrinciple.lean` constructs a positive
     sequence satisfying the $\le 0$ recurrence inequality with two interior
     local minima separated by distance $2$.
   - **Repair**: `no_two_local_minima_separated_of_recurrence_nonneg` proves the
     result under the $\ge 0$ recurrence inequality.
