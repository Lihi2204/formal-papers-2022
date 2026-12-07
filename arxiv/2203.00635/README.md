# Formalization of "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes" (`arXiv:2203.00635v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

- **Title:** Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes
- **Authors:** Michael Grabchak and Piergiacomo Sabino
- **Preprint:** `arXiv:2203.00635v1` (https://arxiv.org/abs/2203.00635)
- **Compiled source:** `Grabchak_Sabino_PTSOUPTSArxiv.tex` (1,291 lines)
- **Root export module:** `Papers/arxiv_2203_00635.lean` (`namespace Papers.arxiv_2203_00635`)

Every compiled mathematical definition, lemma, proposition, theorem, remark, simulation algorithm,
asymptotic acceptance-rate limit, univariate cumulant formula, and stationarity criterion in
Sections 2, 3, 4, and 6 is formalized and proved with zero `sorry`s under standard Lean axioms.
Section 5 (`Numerical Experiments`, including Figures 1–3) consists solely of Python simulation
tables and sample-path plots, carrying no additional mathematical theorem obligations.

## Source & Attribution

- **Original Work:** Michael Grabchak and Piergiacomo Sabino, *"Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes"* (`arXiv:2203.00635v1`, https://arxiv.org/abs/2203.00635).
- **Copyright:** Copyright (c) 2022 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty Disclaimer (§5):** The original material is provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation:** This Lean 4 formalization is an AI-authored adaptation translating and formally proving the mathematical definitions, statements, and arguments of the source paper in Lean 4.
- **Non-Endorsement:** No endorsement of this formalization by the original authors is implied.

## Reusable `PaperLib` Foundations

General, paper-independent theory of Lévy-driven Ornstein–Uhlenbeck processes on $\mathbb{R}^d$ was
contributed as reusable leaf modules (built on `Mathlib` and `TauCeti` Lévy processes, infinitely
divisible laws, and Lévy–Khintchine triplets):

- `PaperLib/Probability/LevyProcess/OrnsteinUhlenbeckFlow.lean` — deterministic damped flows,
  pathwise Lévy–Stieltjes OU integral, and càdlàg flow continuity.
- `PaperLib/Probability/LevyProcess/OrnsteinUhlenbeckKernel.lean` — infinitely divisible OU
  transition kernels `levyOUTransitionKernel`, characteristic function formula, and Chapman–Kolmogorov
  semigroup property.
- `PaperLib/Probability/LevyProcess/LevyOrnsteinUhlenbeck.lean` — Lévy-driven OU processes,
  Markov transition laws, and SDE/integral equivalence.
- `PaperLib/Probability/LevyProcess/StationaryOrnsteinUhlenbeck.lean` — self-decomposability,
  existence of invariant (stationary) OU distributions via the $\log^+$ Lévy-measure integrability
  criterion, and stationary-to-BDLP correspondence.

## Module Index (`Papers/arxiv_2203_00635/`)

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2203_00635/Defs.lean` | Core definitions (`GGa`, `GGSM`, $\ell_{\delta,\eta}$, `IGa`, `IBGM`, `DGGa`, Rosiński measures, $\mathrm{TS}^p_\alpha$ Lévy measures & characteristic exponents) |
| `Papers/arxiv_2203_00635/GGSM.lean` | §2 generalized gamma scale mixtures, Lemma 2.1, Algorithms `GGSM1`/`GGSM2`, power-law sampler $\ell_{\delta,\eta}$, and §2.3 `DGGa` |
| `Papers/arxiv_2203_00635/IncompleteGammaMix.lean` | §2.1 `IGa` normalizing constants, small-$(\eta-1)$ asymptotics, Lemma 2.2 (GGSM representation), and real-power moments |
| `Papers/arxiv_2203_00635/IncompleteGammaSim.lean` | §2.1 Algorithms `IGa1`, `IGa2` ($1/V_1 \to 1$), `M0`, `M1` ($1/V_1^* \to 1/\gamma$), and Remark 1 ($1/V_{1,1}^* \to 0$) |
| `Papers/arxiv_2203_00635/IncompleteGammaSim2.lean` | §2.1 integer-$\gamma$ expansion (6), CDF (7), Algorithm `M2`, Bignami–de Matteis decomposition, Algorithm `BD`, and Algorithm `M3` ($1/V_2^* \to 0$) |
| `Papers/arxiv_2203_00635/IncompleteBetaGammaMix.lean` | §2.2 `IBGM` normalizing constants, mixing law, GGSM representation, and integer-$\gamma$ expansions (8)–(9) |
| `Papers/arxiv_2203_00635/IncompleteBetaGammaAlgo.lean` | §2.2 Proposition 2.3 (real-power moments of `IBGM`), Algorithm `IBGM1`, Algorithm `IBGM2`, and $V_2 \to 1$ as $\eta \downarrow 1$ |
| `Papers/arxiv_2203_00635/IncompleteBetaGammaSim.lean` | §2.2 $\gamma = 1$ mixing samplers: Algorithm $\mathrm{M}^\sharp 0$, log-scale density $f_W$, convexity/concavity regimes, Algorithm $\mathrm{M}^\sharp$-CS, and $L^1$ convergence |
| `Papers/arxiv_2203_00635/IncompleteBetaGammaSim2.lean` | §2.2 integer-$\gamma$ mixing samplers: Algorithm $\mathrm{M}^\sharp 1$ (inverse CDF) and Algorithm $\mathrm{M}^\sharp 2$ (rejection sampling and small-$\eta$ limit) |
| `Papers/arxiv_2203_00635/TemperedStable.lean` | §3 multivariate $\mathrm{TS}^p_\alpha(R, b)$ laws, Lévy–Khintchine triplets, compound Poisson factorization ($\alpha < 0$), univariate cumulants (12), and $p$-RDTS / CTS specializations |
| `Papers/arxiv_2203_00635/OUProcesses.lean` | §4 `IsOUProcess` (incl. `condDistrib_add_ae_eq`), `IsTSOUProcess`, `IsOUTSProcess`, OUTS stationarity criteria, and univariate transition cumulants (14)–(15) |
| `Papers/arxiv_2203_00635/TSOUProcesses.lean` | §4 Theorem 4.1 (exact TSOU transition decomposition, eq. (16)) and the $\alpha = 0$ compound Poisson reduction |
| `Papers/arxiv_2203_00635/OUTSProcesses.lean` | §4 & §6 OUTS decomposition parameters, `outsTransitionDecompMeasure`, `outsCharExp`, radial kernel decomposition, and Fubini/term identities |
| `Papers/arxiv_2203_00635/OUTSProcessesMain.lean` | §4 & §6 Lemma 6.1 (OUTS transition characteristic function) and Theorem 4.2 (exact OUTS transition decomposition, eq. (17)) |
| `Papers/arxiv_2203_00635/OUTSProcessesNeg.lean` | §4 & §6 Theorem 4.3 (OUTS compound Poisson transition law for $\alpha < 0$), Remark 2 ($p$-RDTS / CTS specialization), and non-degenerate witnesses for `IsOUTSProcess` and `IsTSOUProcess` |

## Correspondence with the Paper

All declarations below live in `namespace Papers.arxiv_2203_00635`.

| Paper item (`Grabchak_Sabino_PTSOUPTSArxiv.tex`) | Lean declaration(s) |
| --- | --- |
| §2 GGa & GGSM sampling (`Algorithm GGSM1`, L109–135) | `hasLaw_ggaMeasure_of_gammaMeasure`, `hasLaw_ggsmMeasure` |
| §2 Lemma 2.1 & `Algorithm GGSM2` (L136–154) | `ggsmPDF_le_ggsmEnvelopeConst_mul_ggaPDF`, `ggsmAcceptProb_eq`, `ggsmRejectProb_eq`, `hasLaw_cond_ggsmAccept` |
| §2.1 `IGa` moments & $K^*$ asymptotic (L155–183) | `integral_rpow_igaMeasure`, `integral_rpow_of_hasLaw_igaMeasure`, `tendsto_igaConstKStar_div` |
| §2.1 Lemma 2.2 (, L184–193, L1006–1014) | `igaPDF_eq_setIntegral_ggaPDF_mul_igaMixPDF`, `igaPDF_eq_ggsmPDF`, `igaMeasure_eq_ggsmMeasure` |
| §2.1 Algorithms `IGa1`, `IGa2`, `M0`, `M1`, Remark 1 (L195–259) | `hasLaw_iga1`, `hasLaw_iga2`, `hasLaw_m0`, `hasLaw_m1`, `hasLaw_m1_alt` |
| §2.1 Integer-$\gamma$ expansion (6)–(7), `M2`, `BD`, `M3` (L261–310) | `hasLaw_m2`, `sum_igaBignamiPMF_eq_one`, `hasLaw_bd`, `hasLaw_m3` |
| §2.2 `IBGM` GGSM representation & expansions (8)–(9) (L311–350) | `ibgmPDF_eq_ggsmPDF`, `ibgmMeasure_eq_ggsmMeasure`, `ibgmMixPDF_nat_eq`, `setIntegral_ibgmMixPDF_eq_ibgmMixCDF`, `ibgmConstCStar_nat_eq` |
| §2.2 Proposition 2.3 (, L351–358, L1016–1036) | `integrable_rpow_ibgmMeasure`, `integral_rpow_ibgmMeasure`, `integral_rpow_hasLaw_ibgmMeasure` |
| §2.2 Algorithms `IBGM1`, `IBGM2`, $V_2 \to 1$ (L362–395) | `hasLaw_ibgm1`, `ibgm2AcceptProb_eq`, `ibgm2RejectProb_eq`, `hasLaw_ibgm2`, `tendsto_ibgmEnvelopeV2_one` |
| §2.2 Algorithms $\mathrm{M}^\sharp 0$, $\mathrm{M}^\sharp$-CS, $\mathrm{M}^\sharp 1$, $\mathrm{M}^\sharp 2$ (L397–466) | `hasLaw_mSharp0`, `hasLaw_mSharpCS`, `hasLaw_mSharpCS_exact`, `hasLaw_mSharp1`, `hasLaw_mSharp2`, `mSharp2AcceptProb_eq`, `tendsto_mSharp2AcceptProb_zero` |
| §2.3 Difference generalized gamma `DGGa` (L470–490) | `dggaPDF_eq_ggsmPDF`, `isProbabilityMeasure_dggaMeasure`, `hasLaw_dggaMeasure` |
| §3 $\mathrm{TS}^p_\alpha(R, b)$ laws, compound Poisson ($\alpha < 0$), cumulants (L491–519) | `isLevyMeasure_tsLevyMeasure`, `charFun_tsMeasure`, `tsMeasure_eq_dirac_conv_compoundPoissonMeasure`, `charCumulant_eq_cumulant`, `charCumulant_tsMeasure` |
| §4 Univariate transition cumulants (14)–(15) & stationarity criteria (L532–549, L610–618) | `charCumulant_tsouTransitionKernel_eq`, `charCumulant_outsTransitionKernel_eq`, `exists_invariant_outsTransitionKernel_iff`, `exists_invariant_outsTransitionKernel_of_rpow_tail`, `exists_invariant_outsTransitionKernel_of_alpha_pos` |
| §4 Theorem 4.1 (, eq. (16), L552–579) | `theorem_4_1`, `tsouTransitionDecompMeasure_alpha_zero` |
| §6 Lemma 6.1 (, L1040–1095) | `lemma_6_1_charFun`, `lemma_6_1` |
| §4 Theorem 4.2 (, eq. (17), L581–608) | `charFun_outsTransitionDecompMeasure`, `levyOUTransitionKernel_outs_eq`, `theorem_4_2` |
| §4 Theorem 4.3 (, L622–631, L1097–1110) | `charFun_outsNegTransitionDecompMeasure`, `levyOUTransitionKernel_outsNeg_eq`, `theorem_4_3` |
| §4 Remark 2 (, L637–639) | `remark_2_rdts_dirac`, `remark_2_cts` |
| Non-degenerate process witnesses | `exists_isOUTSProcess_nondegenerate`, `exists_isTSOUProcess_nondegenerate` |

## Formalization Notes

During formalization of `arXiv:2203.00635v1` (`Grabchak_Sabino_PTSOUPTSArxiv.tex`), four localized
inaccuracies in auxiliary prose/algorithmic formulas and several minor typographical slips were
observed, resolved sharply, and formally documented:

1. **Acceptance vs. rejection probability after Algorithm `GGSM2`** (`Grabchak_Sabino_PTSOUPTSArxiv.tex:153`, `arXiv:2203.00635v1`):
   The text writes that "the probability of rejection on a given iteration is given by $1/V$."
   In fact, $1/V$ is the single-iteration *acceptance* probability (`Papers.arxiv_2203_00635.ggsmAcceptProb_eq`),
   while the single-iteration *rejection* probability is $1 - 1/V$ (`Papers.arxiv_2203_00635.ggsmRejectProb_eq`).
   `Papers.arxiv_2203_00635.ggsmRejectProb_ne_inv_envelopeConst_example` verifies on a concrete
   mixing density with $V = e - 1$ that the rejection probability does not equal $1/V$.
2. **Acceptance vs. rejection probability after Algorithm `IBGM2`** (`Grabchak_Sabino_PTSOUPTSArxiv.tex:391`, `arXiv:2203.00635v1`):
   Analogously, the text writes that "the probability of rejection is $1/V_2$."
   In fact, $1/V_2$ is the single-iteration *acceptance* probability (`Papers.arxiv_2203_00635.ibgm2AcceptProb_eq`),
   while the single-iteration *rejection* probability is $1 - 1/V_2$ (`Papers.arxiv_2203_00635.ibgm2RejectProb_eq`).
   `Papers.arxiv_2203_00635.ibgmRejectProb_ne_inv_V2_example` gives an explicit counterexample at
   $\beta = 0, \gamma = 1, p = 1, \eta = e^2$ (where $V_2 = (e^2 + 1)/2$).
3. **Lower summation index in Algorithm `BD` PMF normalization** (`Grabchak_Sabino_PTSOUPTSArxiv.tex:293`, `arXiv:2203.00635v1`):
   The normalization check writes $\sum_{k=1}^{\lfloor (\gamma-1)/2 \rfloor} p_{\beta,\gamma,\eta}(k) = 1$,
   starting at $k = 1$ instead of $k = 0$. Because $p_{\beta,\gamma,\eta}(0) > 0$, the sum starting at
   $k = 1$ is strictly less than $1$ for every $\gamma \ge 1$ (`Papers.arxiv_2203_00635.sum_Icc_one_igaBignamiPMF_lt_one`,
   vanishing for $\gamma \in \{1, 2\}$), whereas the $0$-indexed sum equals $1$ (`Papers.arxiv_2203_00635.sum_igaBignamiPMF_eq_one`).
4. **Convexity vs. concavity of $f_W$ in Algorithm $\mathrm{M}^\sharp$-CS** (`Grabchak_Sabino_PTSOUPTSArxiv.tex:407–420`, `arXiv:2203.00635v1`):
   For $\gamma = 1$ and $\beta \ne 0$, the paper states that the transformed density $f_W$ is convex on
   $[0, 1]$ for all $\beta \ne 0$. In fact, $f_W$ is convex on $[0, 1]$ for $\beta > 0$
   (`Papers.arxiv_2203_00635.convexOn_ibgmLogPDF`), whereas for $\beta < 0$ it is strictly concave
   on $[0, 1]$ (`Papers.arxiv_2203_00635.concaveOn_ibgmLogPDF`,
   `Papers.arxiv_2203_00635.not_convexOn_ibgmLogPDF_of_neg`). The chord-majorant rejection method
   `hasLaw_mSharpCS` / `hasLaw_mSharpCS_exact` is formalized sharply for $\beta > 0$ (which is the
   active regime in Theorem 4.2 when $\gamma = 1, \alpha \ne 0$, while $\alpha < 0$ is handled by
   Theorem 4.3).
5. **Minor typographical slips resolved faithfully:**
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:245`: Algorithm `M1` Step 2 writes $U_2 \le \varphi_1^*(Y)$ for $U \le \varphi_1^*(Y)$ ($U \sim U(0, 1)$ drawn in Step 1).
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:263`: Equation (6) writes $1 < y < \eta$ in the domain condition for $m_{\beta,\gamma,1,\eta}(\theta)$ instead of $1 < \theta < \eta$.
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:287`: Algorithm `BD` writes $H^*_{2k,\beta,\gamma,1,\eta}$ (extra subscript $1$) for $H^*_{2k,\beta,\gamma,\eta}$ defined in L291.
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:301`: $\varphi_2^*(y)$ has argument $y$ on the LHS and $\theta$ on the RHS.
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:555`: Theorem 4.1 eq. (16) writes $\sum_{j=n}^{N} V_n W_n$ for $\sum_{n=1}^{N} V_n W_n$.
   - `Grabchak_Sabino_PTSOUPTSArxiv.tex:586, 1045`: Theorem 4.2 and Lemma 6.1 write $b_0, \dots, b_{\gamma-1}$ / $b_n$ for the drift shifts $b^*_0, \dots, b^*_{\gamma-1}$ defined in L594–604.
