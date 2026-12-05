# Formalization of *On the chaotic expansion for counting processes* (`arXiv:2209.01972v1`)

## Formalization Notes

This document records the statement discrepancies and minor typographical differences found while formalizing Caroline Hillairet and Anthony Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972v1`, compiled source `main.tex`; published in *Electronic Journal of Probability*, 2024, DOI `10.1214/24-ejp1193`). All six structural discrepancies below are witnessed by compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Poisson configuration carriers in `Papers/arxiv-2209.01972/ErrataExamples.lean`, and all amended statements are proved in full.

Non-vacuity of the standing hypotheses (`IsHawkesKernel`, bounded-mark truncation, `IsLinearHawkesProcess`, `MemL2TM`, and the alternating-sum identity) is witnessed under standard Lean axioms by `isHawkesKernel_indicator_half` (`HawkesKernel.lean`), `isLinearHawkesProcess_hawkesH` (`HawkesCoupling.lean`), and `counterexample_characpseudo_L2_divergence` (`ErrataExamples.lean`).

---

### 1. Converse of Theorem 3.13 (`main.tex:621–670`)

- **Printed statement**: Claims that any $F \in L^2(\Omega)$ belongs to $\mathcal{P}^{T,M}$ if and only if
  $$\mathbb{E}[F] = \sum_{j=1}^{+\infty} \frac{(-1)^{j+1}}{j!} \int_{([0,T]\times[0,M])^j} \mathbb{E}[D_{(x_1,\dots,x_j)}^j F]\,dx_1 \cdots dx_j \qquad (\text{Eq. (3.7)}).$$
- **Note**: Two independent obstructions prevent the literal converse:
  1. **Missing $L^{2,T,M}(\Omega)$ hypothesis**: Any centered $F \in L^2(\Omega)$ supported outside $[0, T] \times [0, M]$ has $D^j_x F = 0$ on $([0, T] \times [0, M])^j$ for all $j \ge 1$, so the alternating series equals $0 = \mathbb{E}[F]$, yet $F \notin L^{2,T,M}(\Omega)$ and therefore $F \notin \mathcal{P}^{T,M}$.
  2. **Pointwise stabilization vs. $L^2(\mathbb{P})$ convergence**: Even when $F \in L^{2,T,M}(\Omega)$ (and is $[0, T] \times [0, M]$-window measurable) and Eq. (3.7) holds (equivalently $\mathbb{E}[L^{T,M} F] = 0$), Möbius inversion implies that the partial pseudo-chaotic sums converge pointwise to $F$ on every locally finite configuration, but the $k$-th term $\frac{1}{k!} \int_{([0,T]\times[0,M])^k} c_k\,dN^k$ need not tend to $0$ in $L^2(\mathbb{P})$.
- **Counterexamples (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_characpseudo_outside_rect`: constructs `F_out T ω = N((T, T+1] × [0, 1])(ω) - 1 ∈ L^2(ℙ)` satisfying Eq. (3.7) with `¬ MemL2TM T M (F_out T)` and `F_out T ∉ pseudoChaoticSetTM T M`.
  - `Papers.arxiv_2209_01972.counterexample_characpseudo_L2_divergence`: constructs $F_{\mathrm{div}}(\omega) = g(|\omega \cap [0,1]^2|)$ with $g(n) = (-1)^n \sqrt{n!} / n$ ($n \ge 1$), $g(0) = 0$, proving `MemL2TM 1 1 F_div` and Eq. (3.7), yet the $L^2(\mathbb{P})$ norm of the $k$-th pseudo-chaotic term is bounded below by $\sqrt{e^{-1}/9} > 0$ for all $k \ge 4$, so `F_div ∉ pseudoChaoticSetTM 1 1`.
- **Amended formalization (`PseudoChaoticCharac.lean`)**:
  - `mem_pseudoChaoticSetTM_iff_charac`: exact equivalence $F \in \mathcal{P}^{T,M} \iff F \in L^{2,T,M}(\Omega) \land \text{Eq. (3.7)} \land L^2(\mathbb{P})\text{-convergence}$.
  - `tendsto_pseudoChaosPartialSumTM_pointwise`: unconditional pointwise convergence for $[0, T] \times [0, M]$-window-measurable $F$ with $\mathbb{E}[L^{T,M} F] = 0$.
  - `hasPseudoChaoticExpansionTM_of_window_coeff_bound` and `hasPseudoChaoticExpansionTM_of_window_exp_bound`: sharp $L^2$-convergent sufficient conditions under exponential bounds $|c_k| \le C A^k$ or $|F(\omega)| \le C R^{|\omega \cap [0,T]\times[0,M]|}$.

---

### 2. Deterministic Hawkes System in Proposition 4.4 (`main.tex:753–795`)

- **Printed statements**:
  - Eq. (4.2) (`main.tex:770`) and Eq. (4.3) (`main.tex:780–781`) print $a_1^{\{y_1,\dots,y_n\}} = \mu + \mathbf{1}_{\{\theta_1 \le \mu\}}$ and $a_2^{\{y_1,\dots,y_n\}} = \mu + \Phi(s_2 - s_1)\mathbf{1}_{\{\theta_2 \le a_1\}}$, whereas the proof (`main.tex:813–816`) derives $a_1 = \mu$ and $a_2 = \mu + \Phi(s_2 - s_1)\mathbf{1}_{\{\theta_1 \le a_1\}}$ (because $\lambda_{s_j}$ integrates over the strict past $(0, s_j)$). Also `main.tex:771` writes `j ∈ {2,...,k}` where `k` means `n`.
  - Eq. (4.4) (`main.tex:793`) sums up to $i = n - 1$ for all $t \ge s_n$, omitting the $i = n$ jump contribution $\Phi(t - s_n)\mathbf{1}_{\{\theta_n \le a_n\}}$ when $t > s_n$ (while in Eq. (4.2) the strict-past check at $t = s_n$ excludes $i = n$).
- **Counterexamples (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_prop_systemHawkes_a1`: for $\mu = 1$, $\Phi = \frac{1}{2}\mathbf{1}_{[0,1]}$, $y_1 = (1/2, 1/2)$, proves `hawkesLambda 1 Φ (1/2) (finiteConfig y) = 1 ≠ 2`.
  - `Papers.arxiv_2209_01972.counterexample_prop_systemHawkes_lambdaspecial`: for $t = 1 > s_n$, refutes the $i \le n - 1$ limit for both $n = 1$ (`3/2 ≠ 1`) and $n = 2$ (`2 ≠ 3/2`).
- **Amended formalization (`HawkesTriangular.lean`)**: `hawkesTriangular`, `hawkesTriangular_zero_succ`, `hawkesLambda_finiteConfig_at_jump`, `hawkesLambda_finiteConfig_eq`, and `hawkesLambda_finiteConfig_eq_of_gt`.

---

### 3. Time Horizon, Markov Bound, and Truncated SDE in Theorem 4.5 (`main.tex:821–870`)

- **Printed statements**:
  1. **Untrimmed $c_k$ (`main.tex:836, 841`)**: Eq. (4.6) integrates over $\mathbb{X}^k$ without restricting event times to $t_i \le T$ in $c_k$, giving $c_1(x_1) = \mathbf{1}_{\{\theta_1 \le \mu\}}$, which is neither in $L^2(\mathbb{X})$ nor integrable against $N$ on $\mathbb{X} = \mathbb{R}_+^2$ (note `main.tex:895–898` works on $([0, T] \times [0, M])^k$).
  2. **Markov bound (`main.tex:858`)**: prints $\mathbb{E}[H_T] \le \|\Phi\|_1 (1 - \|\Phi\|_1)^{-1}$ instead of $\mu T (1 - \|\Phi\|_1)^{-1}$.
  3. **Truncated SDE (Eq. (4.7), `main.tex:866`)**: writes $\mathbf{1}_{\{\theta \le \lambda_s\}}$ with the untruncated $\lambda_s$ inside $H_t^M$, whereas Theorem 3.15 requires $\lambda^M$ for $\mathcal{F}^{N^{T,M}}$-adaptedness.
- **Counterexample (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_explicitHawkes_untrimmed_c1`: proves `¬ MemLp c1_untrimmed 2 (spaceMeasure 1)` and `canonN ω (ℝ_+ × [0, 1]) = ⊤` almost surely under `poissonP`, whereas `hawkesHENN 1 Φ T ω < ⊤` almost surely.
- **Amended formalization and scope note**:
  - `HawkesPseudoChaosCoeff.lean`, `HawkesExpansion.lean`: `hawkesPseudoChaosCoeff` includes the indicator restriction $(0, T]^k$. Note that `theorem_explicitHawkes` establishes `HasPseudoChaoticExpansionTM` ($L^2(\Omega)$ convergence) for the truncated process `hawkesTruncH` and almost-sure finite stabilization for the untruncated process `hawkesH` (rather than untruncated $L^2(\Omega)$ convergence as in Definition 3.2(1)).
  - `HawkesCoupling.lean`: `poissonP_compl_hawkesOmegaM_le` proves $(\mu + C (\mu T / (1 - \|\Phi\|_1))) / M$.
  - `HawkesSDE.lean`, `HawkesCoupling.lean`: `(hawkesTruncH M μ Φ, hawkesTruncLambda M μ Φ)` solves the self-consistent truncated SDE and agrees with `(hawkesH μ Φ, hawkesLambda μ Φ)` on `hawkesOmegaM M μ Φ T`.

---

### 4. Printed Convolution Argument in Lemma 5.4 (`main.tex:1022–1042`)

- **Printed statement (Eq. (5.6), `main.tex:1027`)**: Writes the left-hand side as $\int_s^t \int_s^u \Phi_{n-1}(t - r) f(r)\,dr\,du$ with argument $t - r$, whereas the proof (`main.tex:1034`, $F(u) := \int_s^u \Phi_{n-1}(u - r) f(r)\,dr$) and downstream uses in Lemma 5.7 (`main.tex:1187, 1190`) evaluate $\Phi_{n-1}(u - r)$.
- **Counterexample (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_lemma_magic_printed_lhs`: for $\Phi = \frac{1}{2}\mathbf{1}_{[0,1]}$, $f = \mathbf{1}_{[0,1]}$, $n = 3$, $s = 0$, $t = 1$, proves the printed left-hand side equals $1/12$ while the nested right-hand side and repaired left-hand side equal $1/24$.
- **Amended formalization (`HawkesKernel.lean`)**: `lemma_magic` and `lemma_magic_intervalIntegral`.

---

### 5. Chaos-Kernel Codomain in Theorem 2.9 (`main.tex:337–349`)

- **Printed statement (`main.tex:343`)**: Prints the codomain of $f_j^F(x) = \mathbb{E}[D^j_x F]$ as $\mathbb{R}_+$ rather than $\mathbb{R}$.
- **Counterexample (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_chaoticgeneral_codomain_neg`: exhibits $F = L^{1,1} \in L^2(\mathbb{P})$ (`vanishingDensity 1 1 ≥ 0` everywhere) with `chaosKernel 1 (vanishingDensity 1 1) (fun _ ↦ (1/2, 1/2)) = -1 < 0`.
- **Amended formalization (`ChaosMalliavin.lean`, `ChaoticExpansion.lean`)**: `chaosKernel` is $\mathbb{R}$-valued.

---

### 6. Mark Threshold in Discussion 5.3 (`main.tex:1008–1016`)

- **Printed statement (`main.tex:1013`)**: States that any atom $(t_0, \theta_0)$ of $N$ with $\theta_0 > \|\Phi\|_\infty$ is ignored by the branching process $X$.
- **Note**: Generation $1$ accepts every atom with $\theta_0 \le \mu$ regardless of $\|\Phi\|_\infty$. Thus an atom with $\|\Phi\|_\infty < \theta_0 \le \mu$ still triggers jumps in $X^{(1)}$ (and descendants). Invariance holds whenever $\theta_0 > \max(\mu, B)$ for an upper bound $\Phi \le B$ on $[0, \infty)$.
- **Counterexample (`ErrataExamples.lean`)**:
  - `Papers.arxiv_2209_01972.counterexample_discussion_finale_mark_threshold`: for $\mu = 1$, $\Phi = \frac{1}{2}\mathbf{1}_{[0,1]}$ ($\|\Phi\|_\infty = 1/2$), and $z = (1/2, 3/4)$ with $3/4 > 1/2$, proves `branchingSum 1 Φ 1 (PointConfig.empty.insertPt z) = 1 ≠ 0`.
- **Amended formalization (`AlmostHawkes.lean`)**: `branchingGenENN_insertPt_of_gt_max` and `branchingSum_insertPt_of_gt_max`.

---

### 7. Minor Statement, Notational, and Scope Notes

- **Corollary 3.10 (`main.tex:546, 553–573`)**: Displays $\int_{\mathbb{X}^j}$ in the statement while the proof (`main.tex:566`) integrates over $([0, T] \times [0, M])^j$ via Theorem 3.8. Over $([0, T] \times [0, M])^j$ (`hasSum_chaosKernel_rectMeasureTM_boundedCountingTM`), the identity holds unconditionally for any bounded intensity `lam`; over $\mathbb{X}^j$ (`hasSum_chaosKernel_boundedCountingTM` and `hasSum_chaosKernel_boundedCountingTM_of_memL2TM` in `VanishingPoisson.lean`), it holds under `MemL2TM T M (boundedCountingTM T M lam)` (in particular when `lam` depends only on the $[0, T] \times [0, M]$-window, since $\mathcal{F}^N_t$ observes marks $> M$).
- **Lemma 3.12 (`main.tex:583–620`)**: Formalized in $L^2(([0, T] \times [0, M])^k)$ and `rectMeasureTM T M k`-almost everywhere (`hasSum_chaosKernel_pseudoChaosCoeffTM` in `PseudoChaoticLemma.lean`) rather than pointwise for all tuples, since `chaosKernel (k + m) F` is an $L^2$ function.
- **Theorem 3.15 (`main.tex:679–718`)**: `theorem_pseudochaotic_counting` (`PseudoChaoticCharac.lean`) requires `rectTM T M`-window invariance (`hwin`) of `lam` alongside strict-past predictability (`hpred`), and repairs the printed subscript typo $\lambda_{(t_k)}$ in Eq. (3.11) to $\lambda_{t_{(k)}}$.
- **Remark 4.7 (`main.tex:916–928`, containing Eq. (4.10))**: The informal nonlinear Hawkes remark writes $\|h\|_1 \|\Phi\|_1 < 1$ on $h : \mathbb{R} \to \mathbb{R}_+$; standard nonlinear Hawkes stability uses the Lipschitz constant of $h$ (times $\|\Phi\|_1$) rather than the $L^1$ norm of $h$.
- **Theorem 5.2 (`main.tex:1005`)**: Prints $\mathbb{F}^H$ instead of $\mathbb{F}^X$ for the filtration generated by $X$; formalized as `branchingFiltration μ Φ` (`BranchingDef.lean`, `AlmostHawkes.lean`).
- **Lemma 5.8 (`main.tex:1267`)**: Prints $\Phi(r - u)$ in the $n = 1$ integrand where `main.tex:1265–1266` and `1269` evaluate $\Phi(u - r)$; formalized with $\Phi(u - r)$ (`BranchingMartingale.lean`).

## Source & Attribution

- **Title**: *On the chaotic expansion for counting processes*
- **Author(s)**: Caroline Hillairet, Anthony Réveillac
- **Copyright**: Copyright © 2024 Caroline Hillairet, Anthony Réveillac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01972 (`arXiv:2209.01972v1`); DOI: https://doi.org/10.1214/24-ejp1193; Electronic Journal of Probability (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all formalizable definitions, conventions, notations, assumptions, lemmas, propositions, theorems, corollaries, and discussions of `main.tex` (`arXiv:2209.01972v1`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems. All declarations live inside `namespace Papers.arxiv_2209_01972`.

Canonical mathematical carriers are reused from `Mathlib`, `TauCeti`, and `PaperLib`:
- Ground mark–time space `SpaceX := ℝ≥0 × ℝ≥0` equipped with `lebesgueX := Measure.prod nnvolume nnvolume` (`TauCeti.MeasureTheory.Measure.NNReal`).
- Poisson point-process configuration space `ConfigX := PointConfig SpaceX` with unit-intensity Poisson measure `poissonP := poissonConfigMeasure 1 lebesgueX` (`PaperLib.Probability.PointProcess.PoissonConfigMeasure`).
- Causal half-line convolution `halfLineConv`, iterated `ENNReal` convolution `halfLineConvPowENN`, and Volterra resolvent `halfLineResolvent` (`PaperLib.Analysis.IntegralEquation.HalfLineVolterra`).

Six printed statement discrepancies (and several minor proof/notational typos) in `arXiv:2209.01972v1` are amended in the main development and documented alongside compiling standard-Lean-axiom counterexamples on canonical carriers in [Formalization Notes](#formalization-notes). Note that **Remark 4.7** (`main.tex:916–928`; Eq. (4.10)) is an informal remark discussing how bounded-configuration coefficient evaluation extends to nonlinear Hawkes intensities $\lambda_t = h(\mu + \int_{(0,t)} \Phi(t-s)\,dH_s)$ (the general bounded-intensity counting theorem `theorem_pseudochaotic_counting` in `PseudoChaoticCharac.lean` already covers arbitrary bounded predictable intensities, and its printed norm condition $\|h\|_1 \|\Phi\|_1 < 1$ is noted in [Formalization Notes](#formalization-notes)).

## Source-to-Lean Correspondence

| Compiled Item (Label / `main.tex`) | Primary Lean Declarations | Module(s) |
|:--- |:--- |:--- |
| Convention 2.1 (`convention:sums`, L207) | `intSum`, `intSum_of_gt`, `intProd`, `intProd_of_gt` | `Preliminaries.lean` |
| Notation 2.2 (`notation:ordered`, L220) | `orderByTime`, `monotone_fst_orderByTime` | `Preliminaries.lean` |
| Definition 2.3 (`definitin:shifts`, L265) | `addPoints`, `addOnePoint`, `addFinset` | `Preliminaries.lean` |
| Definition 2.4 (`definition:Dn`, L283) | `diffOp`, `diffOne` | `Preliminaries.lean` |
| Proposition 2.5 (`prop:Dnaltenative`, L298) | `iterDiff`, `iterDiff_eq_sum_powerset`, `iterDiff_comp_equiv` | `Preliminaries.lean` |
| Remark 2.6 (L306) | `addFinset`, `addPoints_union_eq` | `Preliminaries.lean` |
| Notation 2.7 (`notation:simplex`, L314) | `offDiag`, `offDiag_comp_equiv` | `FactorialIntegrals.lean` |
| Definition 2.8 (`definition:interated`, `eq:In`, L320) | `factorialInt`, `wienerItoIntTM`, `wienerItoInt` | `FactorialIntegrals.lean`, `WienerItoExtension.lean` |
| Theorem 2.9 (`th:chaoticgeneral`, L337) | `chaosKernel`, `chaotic_expansion_L2`, `chaotic_expansion_unique`, `counterexample_chaoticgeneral_codomain_neg` | `ChaosMalliavin.lean`, `ChaoticExpansion.lean`, `ErrataExamples.lean` |
| Theorem 2.10 (`theorem:generalizedIPP`, L353) | `generalized_malliavin_ibp_TM`, `generalized_malliavin_ibp_chaosKernel`, `generalized_malliavin_ibp` | `MultipleIntegrals.lean`, `ChaosMalliavin.lean` |
| Proposition 2.11 (`prop:derinIj`, L373) | `iterDiff_wienerItoIntTM_tensorPow_le`, `iterDiff_wienerItoIntTM_tensorPow_gt`, `iterDiff_wienerItoInt_tensorPow_le`, `iterDiff_wienerItoInt_tensorPow_gt` | `MalliavinDerivatives.lean`, `ChaosMalliavin.lean` |
| Definition 3.1 (`definition:truncatedstuff`, L393) | `offDiagTM`, `rectMeasureTM`, `MemL2TM` | `FactorialIntegrals.lean`, `ChaoticExpansion.lean` |
| Definition 3.2 (`eq:pseudo`, L407) | `HasPseudoChaoticExpansion`, `HasPseudoChaoticExpansionTM` | `VanishingPoisson.lean` |
| Remarks 3.3 (L426) | `factorialInt_eq_tsum`, `factorialIntTM_def` | `FactorialIntegrals.lean` |
| Definition 3.4 (`eq:setofpseudo`, L439) | `pseudoChaoticSet`, `pseudoChaoticSetTM` | `VanishingPoisson.lean` |
| Def-Prop 3.5 (`definition:truncatedstuffbis`, L452) | `vanishingDensity`, `vanishingMeasure`, `tendsto_eLpNorm_vanishingDensity`, `iterDiff_vanishingDensity` | `VanishingPoisson.lean` |
| Remark 3.6 (L491) | Truncated domain restriction to `rectTM T M` (`vanishingMeasure`) | `VanishingPoisson.lean` |
| Proposition 3.7 (`prop:degatsQTM`, L495) | `integral_vanishingDensity_mul_factorialIntTM_eq_zero`, `integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM` | `VanishingPoisson.lean` |
| Theorem 3.8 (`th:countingexpectation`, L509) | `hasSum_chaosKernel_rectMeasureTM_vanishingDensity`, `hasSum_chaosKernel_vanishingDensity` | `VanishingPoisson.lean` |
| Definition 3.9 (`eq:counting`, L533) | `boundedCountingTM`, `memL2TM_boundedCountingTM` | `VanishingPoisson.lean` |
| Corollary 3.10 (`cor:expectcounting`, L553) | `hasSum_chaosKernel_rectMeasureTM_boundedCountingTM`, `hasSum_chaosKernel_boundedCountingTM_of_memL2TM`, `hasSum_chaosKernel_boundedCountingTM` | `VanishingPoisson.lean` |
| Remark 3.11 (`rk:core`, L575) | `integral_vanishingDensity_mul_boundedCountingTM_eq_zero`, `hasSum_chaosKernel_boundedCountingTM` | `VanishingPoisson.lean` |
| Lemma 3.12 (`lemma:technicalsumderivatives`, L583) | `pseudoChaosCoeffTM`, `hasSum_chaosKernel_pseudoChaosCoeffTM_L2`, `hasSum_chaosKernel_pseudoChaosCoeffTM` | `PseudoChaotic.lean`, `PseudoChaoticAppend.lean`, `PseudoChaoticLemma.lean` |
| Theorem 3.13 (`th:characpseudo`, L621) | `hasSum_chaosKernel_of_mem_pseudoChaoticSetTM`, `mem_pseudoChaoticSetTM_iff_charac`, `hasPseudoChaoticExpansionTM_of_window_coeff_bound`, `hasPseudoChaoticExpansionTM_of_window_exp_bound`, `counterexample_characpseudo_outside_rect`, `counterexample_characpseudo_L2_divergence` | `PseudoChaoticCharac.lean`, `ErrataExamples.lean` |
| Remark 3.14 (L672) | `ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM`, `ae_eq_of_hasPseudoChaoticExpansionTM` | `PseudoChaoticCharac.lean` |
| Theorem 3.15 (`th:pseudochaoticcounting`, L679) | `hasPseudoChaoticExpansionTM_boundedCountingTM`, `pseudoChaosCoeffTM_boundedCountingTM_eq`, `theorem_pseudochaotic_counting` | `PseudoChaoticCharac.lean` |
| Assumption 4.1 (`assumption:Phi`, L720) | `IsHawkesKernel`, `l1Norm`, `isHawkesKernel_indicator_half` | `HawkesKernel.lean` |
| Proposition 4.2 (`prop:Phin`, L728) | `iterConv`, `setIntegral_Ici_iterConv`, `resolventKernel`, `tendsto_sum_iterConv_L1`, `setIntegral_Ici_resolventKernel` | `HawkesKernel.lean` |
| Definition 4.3 (`def:standardHawkes`, L738) | `IsLinearHawkesProcess`, `isLinearHawkesProcess_hawkesH` | `HawkesProcessDef.lean`, `HawkesCoupling.lean` |
| Proposition 4.4 (`prop:systemHawkesdeterministe`, L753) | `finiteConfig`, `hawkesTriangular`, `hawkesLambda_finiteConfig_at_jump`, `hawkesLambda_finiteConfig_eq`, `counterexample_prop_systemHawkes_a1`, `counterexample_prop_systemHawkes_lambdaspecial` | `HawkesTriangular.lean`, `ErrataExamples.lean` |
| Theorem 4.5 (`th:explicitHawkes`, L821) | `hawkesH`, `hawkesLambda`, `hawkesTruncH`, `hawkesOmegaM`, `hawkesPseudoChaosCoeff`, `hawkesPseudoChaosCoeff_eq_triangular`, `ae_tendsto_hawkesPseudoChaos`, `theorem_explicitHawkes`, `counterexample_explicitHawkes_untrimmed_c1` | `HawkesSDE.lean`, `HawkesWellPosedness.lean`, `HawkesCoupling.lean`, `HawkesPseudoChaosCoeff.lean`, `HawkesExpansion.lean`, `ErrataExamples.lean` |
| Remark 4.6 (L912) | `ae_exists_hawkesOmegaM_of_integrable_iSup`, `ae_tendsto_hawkesPseudoChaos_of_integrable_iSup` | `HawkesCoupling.lean`, `HawkesExpansion.lean` |
| Remark 4.7 (`eq:HawkesGeneral`, L916) | Informal nonlinear Hawkes remark (`theorem_pseudochaotic_counting` covers general bounded predictable $\lambda$; see [Formalization Notes](#formalization-notes) for the $\|h\|_1 \|\Phi\|_1 < 1$ typo) | `PseudoChaoticCharac.lean`, [Formalization Notes](#formalization-notes) |
| Discussion 4.8 (`discussion:avantageforHawkes`, L930) | `chaosKernel_one_hawkesH_eq` | `HawkesFirstChaos.lean` |
| Def-Prop 5.1 (`defintion:definitinHawkes`, L963) | `branchingChainKernel`, `branchingGen`, `branchingSum`, `branchingIntensity`, `branchingFiltration`, `tendsto_integral_iSup_abs_branchingSum_sub_sum` | `BranchingDef.lean`, `BranchingExpectations.lean`, `BranchingProcess.lean` |
| Theorem 5.2 (`th:almostHawkes`, L998) | `branchingCompensated`, `branchingCompensatedPred`, `martingale_branchingCompensated_natFiltration`, `martingale_branchingCompensatedPred_branchingFiltration`, `theorem_almostHawkes` | `AlmostHawkes.lean` |
| Discussion 5.3 (`discussion:finale`, L1008) | `integral_branchingSum_eq_integral_hawkesH`, `branchingSum_jump_ge_two_deterministic`, `poissonP_branchingSum_jump_ge_two_pos`, `not_isLinearHawkesProcess_branchingSum`, `branchingSum_insertPt_of_gt_max`, `counterexample_discussion_finale_mark_threshold` | `AlmostHawkes.lean`, `ErrataExamples.lean` |
| Lemma 5.4 (`lemma:magic`, L1022) | `nestedSlice`, `nestedSlice_eq_setIntegral_iterConv`, `lemma_magic`, `counterexample_lemma_magic_printed_lhs` | `HawkesKernel.lean`, `ErrataExamples.lean` |
| Lemma 5.5 (`lemma:Qnu`, L1066) | `branchingCondQ`, `condExp_branchingStieltjesGen_eq_branchingCondQ` | `BranchingMartingale.lean` |
| Notation 5.6 (`eq:hn`, L1140) | `branchingPastIntensityGen`, `branchingPastIntensity` | `BranchingMartingale.lean` |
| Lemma 5.7 (`eq:CalculX`, L1152) | `condExp_branchingSum_sub_eq` | `BranchingMartingale.lean` |
| Lemma 5.8 (`lemma:calcullambda`, L1223) | `condExp_setIntegral_branchingIntensity_eq` | `BranchingMartingale.lean` |

## Module Inventory

- `Papers/arxiv-2209.01972.lean` — Root entry module exporting the formalization.
- `Papers/arxiv-2209.01972/Preliminaries.lean` — Poisson configuration space, `natFiltration`, ordered tuples, add-point operators, `iterDiff`.
- `Papers/arxiv-2209.01972/FactorialIntegrals.lean` — Off-diagonal sets, factorial integrals, `wienerItoIntTM`, tensor-power expansions.
- `Papers/arxiv-2209.01972/MalliavinDerivatives.lean` — Iterated derivatives of truncated Wiener–Itô integrals (`prop:derinIj`).
- `Papers/arxiv-2209.01972/MultipleIntegrals.lean` — Multivariate Mecke identity, $L^2$ bounds, truncated generalized Malliavin IBP.
- `Papers/arxiv-2209.01972/WienerItoExtension.lean` — $L^2$-orthogonality/isometry and full-space extension `wienerItoInt`.
- `Papers/arxiv-2209.01972/ChaosMalliavin.lean` — `chaosKernel`, full-space generalized IBP, full-space tensor-power `iterDiff`.
- `Papers/arxiv-2209.01972/StochasticExponential.lean` — Stochastic exponentials and $L^2$ totality of truncated tensor chaos.
- `Papers/arxiv-2209.01972/ChaoticExpansion.lean` — $L^2(\Omega)$ chaotic expansion (`th:chaoticgeneral`), uniqueness, and `MemL2TM`.
- `Papers/arxiv-2209.01972/VanishingPoisson.lean` — Pseudo-chaotic sets, $L^{T,M}$, $\mathbb{Q}^{T,M}$, `th:countingexpectation`, `cor:expectcounting`.
- `Papers/arxiv-2209.01972/PseudoChaotic.lean` — `pseudoChaosCoeffTM`, $L^2$ estimates, `MemL2TM` convergence.
- `Papers/arxiv-2209.01972/PseudoChaoticAppend.lean` — Product-measure invariance and finite-chaos reduction for `lemma:technicalsumderivatives`.
- `Papers/arxiv-2209.01972/PseudoChaoticLemma.lean` — Proof of Lemma 3.12 (`lemma:technicalsumderivatives`).
- `Papers/arxiv-2209.01972/PseudoChaoticCharac.lean` — Exact characterization of $\mathcal{P}^{T,M}$, $L^2$ sufficient conditions, `th:pseudochaoticcounting`.
- `Papers/arxiv-2209.01972/HawkesKernel.lean` — `IsHawkesKernel`, `iterConv`, `resolventKernel`, and `lemma_magic`.
- `Papers/arxiv-2209.01972/HawkesProcessDef.lean` — `IsLinearHawkesProcess`, left limits, jumps, predictability on `ConfigX`.
- `Papers/arxiv-2209.01972/HawkesSDE.lean` — Picard construction `(hawkesH, hawkesLambda)` and bounded-mark truncation `(hawkesTruncH, hawkesTruncLambda)`.
- `Papers/arxiv-2209.01972/HawkesWellPosedness.lean` — Volterra resolvent mean formulas and a.s. finiteness of `(hawkesH, hawkesLambda)`.
- `Papers/arxiv-2209.01972/HawkesCoupling.lean` — Almost-sure Hawkes SDE, pathwise uniqueness, $\Omega^M$ coupling, Markov tail bounds.
- `Papers/arxiv-2209.01972/HawkesTriangular.lean` — Finite configurations `finiteConfig` and lower-triangular system `hawkesTriangular`.
- `Papers/arxiv-2209.01972/HawkesPseudoChaosCoeff.lean` — Explicit Hawkes coefficients `hawkesPseudoChaosCoeff`, symmetry, support, and $L^2$ bounds.
- `Papers/arxiv-2209.01972/HawkesExpansion.lean` — Almost-sure explicit pseudo-chaotic expansion (`theorem_explicitHawkes` and Remark 4.6).
- `Papers/arxiv-2209.01972/HawkesFirstChaos.lean` — First chaos-kernel formula for `hawkesH` (`chaosKernel_one_hawkesH_eq`).
- `Papers/arxiv-2209.01972/BranchingDef.lean` — Branching chain kernels, generation processes $X_t^{(n)}$, $X_t$, $\ell_t$, and $\mathbb{F}^X$.
- `Papers/arxiv-2209.01972/BranchingExpectations.lean` — Generation expectations, $L^1$ bounds, a.s. finiteness of $X_t$.
- `Papers/arxiv-2209.01972/BranchingProcess.lean` — Sample-path regularity, predictability, and uniform-on-compacts convergence.
- `Papers/arxiv-2209.01972/BranchingMartingale.lean` — Past-history intensities $h_v^s$, `branchingCondQ`, and conditional increment identities.
- `Papers/arxiv-2209.01972/AlmostHawkes.lean` — Martingale theorem (`theorem_almostHawkes`), jumps $\ge 2$, and large-mark invariance.
- `Papers/arxiv-2209.01972/ErrataExamples.lean` — Standard-Lean-axiom counterexamples for the discrepancies in `## Formalization Notes` and joint non-vacuity witness `nonvacuity_headline_hypotheses`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_01972'
lake exe axioms --module 'Papers.arxiv_2209_01972'
```
