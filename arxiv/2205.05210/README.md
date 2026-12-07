# Hilbert-Type Operators Acting Between Weighted Fock Spaces (`arXiv:2205.05210v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianjun Jin, Shuan Tang, and Xiaogao Feng, *Hilbert-type operators acting
between weighted Fock spaces* (`arXiv:2205.05210v5`, *Complex Anal. Oper. Theory* **16**, 103
(2022)).

## Source & Attribution

- **Title**: *Hilbert-type operators acting between weighted Fock spaces*
- **Author(s)**: Jianjun Jin, Shuan Tang, Xiaogao Feng
- **Copyright**: Copyright © 2022 Jianjun Jin, Shuan Tang, Xiaogao Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05210 (`arXiv:2205.05210v5`); DOI:
  https://doi.org/10.1007/s11785-022-01284-x; Complex Anal. Oper. Theory 16, 103 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

All compiled definitions, remarks, lemmas, theorems, and propositions in Sections 1–6 of
`main.tex` are formalized inside `namespace Papers.arxiv_2205_05210`
with no `sorry`s. Four minor statement discrepancies in `arXiv:2205.05210v5` (Remarks 1.3, 1.4,
Lemma 2.1 for $0 < \theta < 1$, and Remark 6.1(3)) are proved false as printed via explicit
counterexamples and proved in sharply repaired form; see `## Formalization Notes` below.

## Module Map

- [Papers/arxiv-2205.05210.lean](Papers/arxiv_2205_05210/) — root export importing all paper modules.
- [Defs.lean](Papers/arxiv_2205_05210/Defs.lean) — origin Taylor coefficients (`entireTaylorCoeff`), Remark 1.2
  (`differentiable_tsum_of_summable_weightedFock`), and the Hilbert space
  `WeightedFockSpace θ α` ($\mathcal{F}^2_{\theta, \alpha}$).
- [FockProperties.lean](Papers/arxiv_2205_05210/FockProperties.lean) — Taylor Parseval identity for
  `Complex.BargmannFockSpace 1`, Remark 1.1 (`weightedFockZeroEquivBargmannFock`,
  `FockSobolevSpace`, Cho–Zhu characterization `forall_memLp_iteratedDeriv_iff_memLp_zpow_mul`,
  `weightedFockNatEquivFockSobolev`), Remark 1.3 (`WeightedFockSpace.norm_apply_le_sqrt_tsum`,
  repaired `exists_norm_apply_le_exp_sq`, `exists_norm_apply_le_exp_sq_of_rpow_neg_le_one`,
  counterexample `not_exists_norm_apply_le_exp_sq_without_prefactor`), `WeightedHardySpace`
  holomorphicity (`isDiscWeight_sq_of_tendsto_ratio`, `WeightedHardySpace.differentiableOn_of_ratio`),
  and Remark 1.4 (`weightedFockToDiskHardyEquiv`, reproducing kernel `weightedFockKernel`,
  `reproducingKernelVec`, `weightedFockKernel_zero`, repaired `weightedFockKernel_neg_one`, and
  counterexample `weightedFockKernel_neg_one_ne_printed_formula`).
- [OperatorDefs.lean](Papers/arxiv_2205_05210/OperatorDefs.lean) — $s$-Carleson and vanishing $s$-Carleson measures on
  $[0, 1)$ (`IsUnitIntervalCarleson`, `IsVanishingUnitIntervalCarleson`, `carlesonMoment`,
  `weightedIntervalMeasure`, `weightedCarlesonMoment`) and Fock matrix operator predicates
  (`IsBoundedHilbertTypeOp`, `IsBoundedMeasureHilbertOp`, `IsCompactMeasureHilbertOp`,
  `IsBoundedCheckHilbertOp`, `IsBoundedWeightedMeasureHilbertOp`,
  `IsCompactWeightedMeasureHilbertOp`, `mkWeightedFockMatrixCLM`).
- [Lemmas.lean](Papers/arxiv_2205_05210/Lemmas.lean) — Section 2 Beta function (`realBeta`), Lemma 2.1 (`schurWeightOne`,
  `schurWeightTwo`, `schurWeightOne_le_of_one_le`, `schurWeightOne_le`,
  `schurWeightTwo_le_of_one_le`, `schurWeightTwo_le`, counterexamples
  `not_schurWeightOne_le_realBeta_tenth` and `not_schurWeightTwo_le_realBeta_tenth`), Lemma 2.2
  (`carlesonMoment_eq_mul_integral_tail`, `exists_carlesonMoment_le`, `carlesonMoment_isLittleO`),
  and Lemma 2.3 (`checkHilbertCLM`, `isBoundedCheckHilbertOp`,
  `tsum_tail_fockMatrixOpCoeff_le_of_tail_le_checkHilbertKernel`).
- [HilbertBoundedness.lean](Papers/arxiv_2205_05210/HilbertBoundedness.lean) — line 185 integral identity
  (`one_div_add_add_one_eq_integral`), Theorem 1.5 (`isBoundedHilbertTypeOp_iff_le`), Section 4
  power-series estimate (`exists_asymp_tsum_nat_rpow_mul_pow_sq`), and Theorem 1.6
  (`isBoundedMeasureHilbertOp_iff_isCarleson`).
- [HilbertCompactness.lean](Papers/arxiv_2205_05210/HilbertCompactness.lean) — finite-rank truncations
  (`truncatedMeasureHilbertCLM`, `isCompactOperator_truncatedMeasureHilbertCLM`), weak convergence of
  $\widetilde{f}_w$ (`compactTestVec`, `tendsto_inner_testVec`), and Theorem 1.7
  (`isCompactMeasureHilbertOp_iff_isVanishingCarleson`).
- [DiskDefs.lean](Papers/arxiv_2205_05210/DiskDefs.lean) — unit-disc weighted Dirichlet-type spaces
  `DiskWeightedDirichletSpace p α` ($D^p_\alpha(\mathbb{D})$), `IsDiskHolomorphicSpace`, Property
  $(\star)$ (`HasMonotoneTaylorProperty`), and $\widehat{\mathbf{H}}_\lambda$ boundedness
  (`IsBoundedDiskHilbertTypeOp`).
- [DiskRemarks.lean](Papers/arxiv_2205_05210/DiskRemarks.lean) — `diskWeightedBergmanZeroEquiv`,
  `diskWeightedDirichletZeroEquiv`, $L^2$ explicit-exponent characterizations and Property $(\star)$
  (`mem_diskWeightedBergman_two_iff_summable`, `hasMonotoneTaylorProperty_diskWeightedBergman_two`,
  `mem_diskWeightedDirichlet_two_iff_summable`,
  `hasMonotoneTaylorProperty_diskWeightedDirichlet_two`), Remark 6.1(3) counterexample
  (`counterexample_remark_bergman_printed_exponent`), and Proposition 6.2
  (`one_le_of_isBoundedDiskHilbertTypeOp`).
- [MonotoneTaylorHardy.lean](Papers/arxiv_2205_05210/MonotoneTaylorHardy.lean) — continuous and head discrete Hardy
  inequalities, Remark 6.1(1) (`mem_diskHardy_iff_summable_of_antitone` with exponent $p - 2$,
  `hasMonotoneTaylorProperty_diskHardy`), and Proposition 6.2 for `DiskHardySpace p`
  ($1 < p < \infty$, `one_le_of_isBoundedDiskHilbertTypeOp_diskHardy`).
- [MonotoneTaylorBergman.lean](Papers/arxiv_2205_05210/MonotoneTaylorBergman.lean) — tail discrete Hardy inequality
  (`discrete_hardy_tail`), uniform two-sided radial Beta asymptotics, repaired Remark 6.1(3)
  (`mem_diskWeightedBergman_iff_summable_of_antitone` and
  `hasMonotoneTaylorProperty_diskWeightedBergman`, exponent $p - 3 - \alpha$), and Proposition 6.2
  for `DiskWeightedBergmanSpace p α` ($1 < p < \infty$,
  `one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedBergman`).
- [MonotoneTaylorDirichlet.lean](Papers/arxiv_2205_05210/MonotoneTaylorDirichlet.lean) — derivative radial-mean circle
  bounds, Remark 6.1(2) (`mem_diskWeightedDirichlet_iff_summable_of_antitone` and
  `hasMonotoneTaylorProperty_diskWeightedDirichlet`, exponent $2p - 3 - \alpha$), and
  Proposition 6.2 for `DiskWeightedDirichletSpace p α` ($1 < p < \infty$,
  `one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedDirichlet`).
- [WeightedMeasureOperators.lean](Papers/arxiv_2205_05210/WeightedMeasureOperators.lean) — Remark 6.3 kernel equivalences
  (`hilbertTypeKernel_two_sided_rpow`, `exists_hilbertTypeKernel_asymp_integral`), Proposition 6.4
  (`isBoundedWeightedMeasureHilbertOp_iff_isCarleson`,
  `isCompactWeightedMeasureHilbertOp_iff_isVanishingCarleson`), non-zero Lebesgue/Beta measure
  witnesses separating boundedness from compactness, and concrete intended-domain witnesses for
  Theorem 1.5 (`isBoundedHilbertTypeOp_one_zero_zero`, `not_isBoundedHilbertTypeOp_half_zero_zero`)
  and Proposition 6.2 (`isBoundedDiskHilbertTypeOp_diskHardy_two_one`).

## Formalization Notes

Four minor statement discrepancies in `main.tex` (`arXiv:2205.05210v5`)
are false as literally printed under the standing hypotheses; none affect the main theorems
(Theorems 1.5, 1.6, 1.7, Proposition 6.2, or Proposition 6.4). Each is accompanied by a formal
counterexample and a sharp repaired theorem proved under standard Lean axioms.

### 1. Pointwise Exponential Growth Bound (Remark 1.3, `main.tex:138–142`, `arXiv:2205.05210v5`)

- **Printed claim**: For every $\theta > 0$, $\alpha \in \mathbb{R}$, and
  $f \in \mathcal{F}^2_{\theta, \alpha}$, $|f(z)| \le e^{C|z|^2} \|f\|_{\theta, \alpha}$ for all
  $z \in \mathbb{C}$ for some constant $C > 0$ depending only on $\theta, \alpha$.
- **Observation**: At $z = 0$, $e^{C|0|^2} = 1$, whereas for $f(z) \equiv 1$ one has $|f(0)| = 1$
  and $\|f\|_{\theta, \alpha} = \theta^{\alpha / 2}$. Whenever $\theta^{-\alpha} > 1$ (e.g.
  $\theta = 1/2, \alpha = 1$, where $\|1\|_{1/2, 1} = 1/\sqrt{2} < 1$), no constant $C > 0$ makes
  the unprefactored bound hold.
- **Counterexample**: `Papers.arxiv_2205_05210.not_exists_norm_apply_le_exp_sq_without_prefactor`
  (`FockProperties.lean`), instantiating $\theta = 1/2$, $\alpha = 1$, $f(z) = 1$, and $z = 0$.
- **Sharp repair**: `Papers.arxiv_2205_05210.exists_norm_apply_le_exp_sq` proves the bound with a
  multiplicative prefactor $C_1 > 0$ (`‖f z‖ ≤ C₁ * Real.exp (C * ‖z‖ ^ 2) * ‖f‖`) for all
  $\theta > 0$ and $\alpha \in \mathbb{R}$, and
  `Papers.arxiv_2205_05210.exists_norm_apply_le_exp_sq_of_rpow_neg_le_one` establishes the sharp
  prefactor-free criterion under $\theta^{-\alpha} \le 1$.

### 2. Reproducing Kernel at $\alpha = -1$ (Remark 1.4, `main.tex:162`, `arXiv:2205.05210v5`)

- **Printed claim**: For $\theta \in \mathbb{N}$ and $\alpha = -1$,
  $K_{\theta, -1}(z, w) = e^{z\overline{w}}(z\overline{w} + \alpha)$.
- **Observation**: In $K_{\theta, -1}(z, w) = \sum_{n=0}^\infty (n + \theta)\,\frac{(z\overline{w})^n}{n!}$,
  the constant term is $\theta$ rather than $\alpha = -1$, so the identity is
  $e^{z\overline{w}}(z\overline{w} + \theta)$.
- **Counterexample**: `Papers.arxiv_2205_05210.weightedFockKernel_neg_one_ne_printed_formula`
  (`FockProperties.lean`), showing $K_{2, -1}(0, 0) = 2 \ne -1$ at $\theta = 2 \in \mathbb{N}$,
  $\alpha = -1$, $z = w = 0$.
- **Sharp repair**: `Papers.arxiv_2205_05210.weightedFockKernel_neg_one` (`FockProperties.lean`)
  proves $K_{\theta, -1}(z, w) = e^{z\overline{w}}(z\overline{w} + \theta)$ for all $\theta \in \mathbb{R}$.

### 3. Beta Constant in Schur Weight Bounds for $0 < \theta < 1$ (Lemma 2.1, `main.tex:213–248`, `arXiv:2205.05210v5`)

- **Printed claim** (Lemma 2.1, (2.1)–(2.2)): For all $\theta > 0$ and
  $-1 < \alpha, \beta < 1$,
  $w^{[1]}_{\alpha, \beta}(n) \le B(\frac{1 + \beta}{2}, \frac{1 - \alpha}{2})(n + \theta)^{-\beta}$
  and
  $w^{[2]}_{\alpha, \beta}(k) \le B(\frac{1 + \beta}{2}, \frac{1 - \alpha}{2})(k + \theta)^{\alpha}$.
- **Observation**: Bounding the $k = 0$ (resp. $n = 0$) term at $x = \theta$ by the integral over
  $(\theta - 1, \theta) \subseteq (0, \infty)$ requires $\theta \ge 1$. When $0 < \theta < 1$, the
  $k = 0$ term alone can exceed the stated Beta constant (at $\theta = 1/10, \alpha = 0, \beta = 0,
  n = 0$, the $k = 0$ term is $(2\theta)^{-1} = 5 > \pi = B(1/2, 1/2)$).
- **Counterexamples**: `Papers.arxiv_2205_05210.not_schurWeightOne_le_realBeta_tenth` and
  `Papers.arxiv_2205_05210.not_schurWeightTwo_le_realBeta_tenth` (`Lemmas.lean`) at
  $\theta = 1/10, \alpha = 0, \beta = 0, n = 0$ (resp. $k = 0$).
- **Sharp repair**: `Papers.arxiv_2205_05210.schurWeightOne_le_of_one_le` and
  `Papers.arxiv_2205_05210.schurWeightTwo_le_of_one_le` (`Lemmas.lean`) prove the exact printed
  constant for $1 \le \theta$; `Papers.arxiv_2205_05210.schurWeightOne_le` and
  `Papers.arxiv_2205_05210.schurWeightTwo_le` prove the universal bound with constant
  $B((1 + \beta)/2, (1 - \alpha)/2) + \theta^{-1}$ for all $\theta > 0$, preserving Lemma 2.3 and
  Sections 3–5.

### 4. Property $(\star)$ Exponent for Weighted Bergman Spaces (Remark 6.1(3), `main.tex:470–474`, `arXiv:2205.05210v5`)

- **Printed claim**: For $1 < p < \infty$, $-1 < \alpha < p - 2$, and
  $f(z) = \sum_{n=0}^\infty a_n z^n \in \mathcal{H}(\mathbb{D})$ with non-negative decreasing
  coefficients $\{a_n\}_{n=0}^\infty$, $f \in A^p_\alpha(\mathbb{D})$ if and only if
  $\sum_{n=1}^\infty n^{2p - 3 - \alpha} a_n^p < \infty$.
- **Observation**: The exponent $2p - 3 - \alpha$ applies to the weighted Dirichlet space
  $D^p_\alpha(\mathbb{D})$ (Remark 6.1(2), `main.tex:465`), whereas for the weighted Bergman space
  $A^p_\alpha(\mathbb{D})$ (no derivative factor $n^p$) the true exponent is $p - 3 - \alpha$
  (matching $p - 3 - \alpha > -1 \iff \alpha < p - 2$).
- **Counterexample**: `Papers.arxiv_2205_05210.counterexample_remark_bergman_printed_exponent`
  (`DiskRemarks.lean`), constructing $a_n = (n + 1)^{-1}$ in $A^4_0(\mathbb{D})$ ($p = 4, \alpha = 0$,
  where $p - 3 - \alpha = 1$ and $2p - 3 - \alpha = 5$): $\sum_{n=0}^\infty a_n z^n \in
  A^4_0(\mathbb{D})$ while $\sum_{n=1}^\infty n^5 a_n^4 = \infty$.
- **Sharp repair**: `Papers.arxiv_2205_05210.mem_diskWeightedBergman_two_iff_summable` and
  `Papers.arxiv_2205_05210.hasMonotoneTaylorProperty_diskWeightedBergman_two`
  (`DiskRemarks.lean`, for $p = 2, \alpha > -1$ / $-1 < \alpha < 0$ with explicit exponent
  $G = -1 - \alpha$), and `Papers.arxiv_2205_05210.mem_diskWeightedBergman_iff_summable_of_antitone`
  together with `Papers.arxiv_2205_05210.hasMonotoneTaylorProperty_diskWeightedBergman`
  (`MonotoneTaylorBergman.lean`, for all $1 < p < \infty, \alpha > -1$ / $-1 < \alpha < p - 2$
  with explicit exponent $G = p - 3 - \alpha$), preserving Proposition 6.2 for
  $A^p_\alpha(\mathbb{D})$.

### Proof Adaptation Notes

In a few internal proof passages of `main.tex`, minor typographical slips are bypassed directly
within the verified proofs of the main theorems:
- In Section 3 (`main.tex:329, 342–348`), the index typo $(n + \theta)^{-1 - \varepsilon}$ (for
  $(k + \theta)^{-1 - \varepsilon}$), the prefactor $(n + \alpha)$ (for $(n + \theta)$), and the
  lower-tail integral $\int_{(1+\theta)/(n+\theta)}^\infty (1+t)^{-\lambda}
  t^{-(\alpha+1+\varepsilon)/2}\,\mathrm{d}t$ (which diverges when $\lambda + (\alpha + 1 +
  \varepsilon)/2 \le 1$) are replaced in `not_isBoundedHilbertTypeOp_of_lt` (`HilbertBoundedness.lean`)
  by restricting the integral lower bound to $(1, 2]$ after deducing improper integrability from row
  summability of the assumed bounded operator.
- In Section 5 (`main.tex:410, 414`), the display for $\|(\mathbf{H}_\mu -
  \mathbf{H}_\mu^{[\mathfrak{N}]})(f)\|_{\theta, \beta}^2$ omits the $n!$ weight and the
  $(n!)^{-1/2}\sqrt{k!}$ factors; `tendsto_truncatedMeasureHilbertCLM` (`HilbertCompactness.lean`)
  retains the exact weighted $\ell^2$ norm and row scaling.
- In Proposition 6.4 (`WeightedMeasureOperators.lean`), once `weightedIntervalMeasure lam μ` is finite
  on $[0, 1)$, the characterizations hold for arbitrary real $\lambda$, while $\lambda > 0$ is
  explicitly used in Remark 6.3 (`exists_hilbertTypeKernel_asymp_integral`) and for finiteness of the
  weighted Lebesgue witness (`isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume`).
