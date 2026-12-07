# Formalization of arXiv:2207.12277v1 — *Asymptotic regimes of an integro-difference equation with discontinuous kernel*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Omar Abdul Halim and Mohammad El Smaily, *Asymptotic regimes of an integro-difference equation with discontinuous kernel* ([arXiv:2207.12277v1](https://arxiv.org/abs/2207.12277); published in *Journal of Dynamics and Differential Equations*, DOI `10.1007/s10884-023-10251-9`)
- **Source**: `paper-Final.tex`
- **Root module**: `Papers/arxiv_2207_12277.lean` (`namespace Papers.arxiv_2207_12277`)
- **Shared library foundations reused**:
  - `PaperLib.Analysis.IntegralEquation.{Compact,HilbertSchmidt}`
  - `PaperLib.Analysis.Normed.KreinRutman.Theorem`
  - `PaperLib.SetTheory.Descriptive.VitaliSet`
  - `TauCeti.MeasureTheory.Function.Lp.{DominatedConvergence,Order}`
- **Status**: Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotic regimes of an integro-difference equation with discontinuous kernel*
- **Author(s)**: Omar Abdul Halim, Mohammad El Smaily
- **Copyright**: Copyright © 2022 Omar Abdul Halim, Mohammad El Smaily (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12277 (`arXiv:2207.12277v1`); arXiv math.AP (2022); published in *Journal of Dynamics and Differential Equations* (DOI `10.1007/s10884-023-10251-9`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All declarations live strictly inside `namespace Papers.arxiv_2207_12277`.

1. **Domain Measure, Partitions, Hypotheses, and Operators (`Defs.lean`)**:
   - Realizes $\Omega = (-a, a)$ with `omegaMeasure a = volume.restrict (Set.Ioo (-a) a)` (`scoped instance instIsFiniteMeasureOmegaMeasure`, total mass `2 * a`) and partition endpoints/intervals `partitionEndpoint`, `partitionInterval` over `Fin (n + 1)` with splitting and integral decomposition APIs (`integral_eq_sum_partitionInterval`).
   - Formalizes `(H1)` (`IsPiecewiseContinuousKernel`) repairing the omitted $i = 0$ / $j = 0$ patch indices and interface slice measurability, `(H2)` (`IsBoundedContinuousNonneg` and repaired `IsBoundedRightContinuousNonneg`), `(H3)` (`IsSublinearGrowth` and `IsGrowthNonlinearity` using the right derivative at $0$), the nonlinear operator $\mathcal{T}$ (`ideOp`), stationary solutions (`IsStationarySolution`, `isStationarySolution_zero`), the $L^2$ Hilbert–Schmidt linearization $\mathcal{T}_0$ (`ideLinearOp` via `hilbertSchmidtIntegralCLM`), the space $X$ (`MemPiecewiseContinuousL2`, `memPiecewiseContinuousL2_zero`), and both equicontinuity notions (`IsPointwiseEquicontinuousOn`, `IsUniformlyEquicontinuousOn`).
2. **Principal Eigenpair and Spectral Radius Lower Bound (`Spectrum.lean`)**:
   - Proves `isTotalCone_nonnegConeL2` via `TauCeti.MeasureTheory.Function.Lp.Order`, compactness `isCompactOperator_ideLinearOp`, cone invariance `mapsTo_nonneg_ideLinearOp`, and the spectral radius lower bound $r_0 \delta (2a) \le r(\mathcal{T}_0)$ (`lower_estimate_gelfandRadius_ideLinearOp`, `gelfandRadius_ideLinearOp_pos`).
   - Recalls Theorem A (`krein_rutman_theorem`, ) from `ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius`, proves Proposition 1 (`proposition_principal_eigen`, ), and constructs a pointwise strictly positive bounded representative of the principal eigenfunction (`exists_pos_bounded_eigenfunction_ideLinearOp`).
3. **Equicontinuity, Space $X$ Invariance, Monotonicity, and Comparison (`Properties.lean`)**:
   - Proves Lemma 3 (`isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn`), Lemma 4 (`memPiecewiseContinuousL2_ideOp`, `memPiecewiseContinuousL2_ideOp_iterate`, `stationarySolution_memPiecewiseContinuousL2`, `memPiecewiseContinuousL2_of_tendsto_ideOp_iterate`) without requiring continuous boundary extensions to rectangle closures, and Lemma 5 (`ideOp_iterate_mono_on`, `monotone_ideOp_iterate`, `antitone_ideOp_iterate`).
   - Proves Lemma 6 (`isStationarySolution_of_tendsto_ideOp_iterate`, `tendsto_eLpNorm_ideOp_iterate_of_tendsto`, `tendsto_toLp_ideOp_iterate_of_tendsto`), Lemma 1 (`isNonneg_of_isStationarySolution`, `exists_pos_le_of_isStationarySolution_of_ne_zero`, `pos_of_isStationarySolution_of_ne_zero`), Lemma 2 (`le_of_ideOp_sub_super_aestronglyMeasurable`, `le_of_ideOp_sub_super` via `sSup` without open-interval attainment), and Corollary 2 (`stationarySolution_eqOn_of_ne_zero`).
4. **Asymptotic Regimes & Extinction Threshold (`Convergence.lean`)**:
   - **Theorem 1** (`convergence_to_equil`, ): for $F(0) = 0$ and $\lambda_0 \le 1$, $0$ is a stationary solution in $X$, is the unique stationary solution in $X$ on $(-a, a)$, and $u_n \to 0$ in $L^2((-a, a))$.
   - **Mortality bound & Corollary 1** (`gelfandRadius_ideLinearOp_le_of_integral_le_one`, `r0_theorem`, ): $\int_{-a}^a k(x, y)\,dy \le 1$ forces $\lambda_0 \le r_0$, giving extinction whenever $r_0 \le 1$ under `IsSublinearGrowth`.
   - **Theorem 2** (`nonzero_equilibrium`, ): for $F(0) = 0$, $\lambda_0 > 1$, and $u_0 \in X$ nonnegative and nonzero in $L^2((-a, a))$, existence of a unique strictly positive stationary solution $w \in X$ and $L^2$ convergence $u_n \to w$.
   - **Theorem 3** (`case_F_zero_pos`, ): for $F(0) > 0$ and right-continuous bounded nonlinearity `(H2')`, unconditional existence, uniqueness, strict positivity, and $L^2$ convergence to $w \in X$ for any $u_0 \in X$.
5. **Intended-Domain Benchmarks & Source Discrepancy Disproofs (`Witnesses.lean`)**:
   - Defines concrete discontinuous two-patch dispersal kernels (`twoPatchKernel`), discontinuous initial profiles (`twoPatchInit`), and Beverton–Holt growth nonlinearities (`bevertonHoltFn`).
   - Certifies joint intended-domain non-vacuity of every main result (`witness_proposition_principal_eigen`, `witness_convergence_to_equil`, `witness_r0_theorem`, `witness_nonzero_equilibrium`, `witness_case_F_zero_pos`) and supplies compiling Lean 4 counterexamples for all six documented source discrepancies (`erratum_1a_*` through `erratum_pointwise_nonzero_u0_counterexample`).

## Source-to-Lean Correspondence

| Paper Item (`paper-Final.tex`, `arXiv:2207.12277v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2207_12277.*`) |
| :--- | :--- | :--- |
| Sec. 1, Eq. `\eqref{IDE}`, Def. , Stationary soln., `(H1)`–`(H3)`, Def. , Eq. `\eqref{set.X}`, Equicontinuity (lines 52–98, 229–246) | `Defs.lean` | `omegaMeasure`, `partitionEndpoint`, `partitionInterval`, `IsPiecewiseContinuousKernel`, `IsBoundedContinuousNonneg`, `IsBoundedRightContinuousNonneg`, `IsSublinearGrowth`, `IsGrowthNonlinearity`, `ideOp`, `IsStationarySolution`, `isStationarySolution_zero`, `ideLinearOp`, `IsPiecewiseContinuousOn`, `MemPiecewiseContinuousL2`, `memPiecewiseContinuousL2_zero`, `IsPointwiseEquicontinuousOn`, `IsUniformlyEquicontinuousOn` |
| Sec. 1, Thm. A, Prop. 1, Eq. `\eqref{lower.estimate}` (lines 102–136) | `Spectrum.lean` | `nonnegConeL2`, `isTotalCone_nonnegConeL2`, `isCompactOperator_ideLinearOp`, `mapsTo_nonneg_ideLinearOp`, `lower_estimate_gelfandRadius_ideLinearOp`, `gelfandRadius_ideLinearOp_pos`, `krein_rutman_theorem`, `proposition_principal_eigen`, `exists_pos_bounded_eigenfunction_ideLinearOp` |
| Sec. 2, Lemma 3 (, line 249) | `Properties.lean` | `isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn` |
| Sec. 2, Lemma 4 (, lines 258–282) | `Properties.lean` | `continuousOn_ideOp_Ioo_sdiff_range`, `memLp_ideOp`, `memPiecewiseContinuousL2_ideOp`, `memPiecewiseContinuousL2_ideOp_iterate`, `stationarySolution_memPiecewiseContinuousL2`, `memPiecewiseContinuousL2_of_tendsto_ideOp_iterate` |
| Sec. 2, Lemma 5 (, lines 285–294) | `Properties.lean` | `ideOp_iterate_mono_on`, `monotone_ideOp_iterate`, `antitone_ideOp_iterate` |
| Sec. 2, Lemma 6 (, lines 297–313) | `Properties.lean` | `isStationarySolution_of_tendsto_ideOp_iterate`, `tendsto_eLpNorm_ideOp_iterate_of_tendsto`, `tendsto_toLp_ideOp_iterate_of_tendsto` |
| Sec. 2, Lemma 1 (, lines 185–191) | `Properties.lean` | `isNonneg_of_isStationarySolution`, `exists_pos_le_of_isStationarySolution_of_ne_zero`, `pos_of_isStationarySolution_of_ne_zero` |
| Sec. 2, Lemma 2 (, lines 194–215), Cor. 2 (, lines 221–225) | `Properties.lean` | `le_of_ideOp_sub_super_aestronglyMeasurable`, `le_of_ideOp_sub_super`, `stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable`, `stationarySolution_eqOn_of_ne_zero` |
| Sec. 1–2, Thm. 1 (, lines 140–148, 321–360) | `Convergence.lean` | `convergence_to_equil` |
| Sec. 1–2, Eq. `\eqref{mortality}`, Cor. 1 (, lines 154–164, 361–377) | `Convergence.lean` | `gelfandRadius_ideLinearOp_le_of_integral_le_one`, `gelfandRadius_ideLinearOp_le_one`, `r0_theorem` |
| Sec. 1–2, Thm. 2 (, lines 166–171, 380–432) | `Convergence.lean` | `nonzero_equilibrium` |
| Sec. 1–2, Thm. 3 (, lines 173–179, 441–455) | `Convergence.lean` | `case_F_zero_pos` |
| Intended-domain witnesses & Errata 1a, 1b, 2, 3, 4, Thm. 2 $u_0 \not\equiv 0$ disproofs | `Witnesses.lean` | `twoPatchKernel`, `twoPatchInit`, `bevertonHoltFn`, `witness_proposition_principal_eigen`, `witness_convergence_to_equil`, `witness_r0_theorem`, `witness_nonzero_equilibrium`, `witness_case_F_zero_pos`, `erratum_1a_piecewise_continuity_gap`, `erratum_1b_slice_measurability_missing`, `erratum_2_no_two_sided_deriv_at_zero`, `erratum_3_r0_theorem_hypotheses_inconsistent`, `erratum_4_H2_continuity_incompatible_with_F0_pos`, `erratum_pointwise_nonzero_u0_counterexample` |

## Formalization Notes

Six statement discrepancies in the source text (1a: omitted $i = 0, j = 0$ continuity pieces in `(H1)`; 1b: unspecified slice measurability along interface lines $x = a_i$ in `(H1)`; 2: two-sided differentiability at $0$ in `(H3)`; 3: conflicting `(H3)` ($r_0 > 1$) vs $r_0 \le 1$ in Corollary 1; 4: global continuity `(H2)` vs $F(0) > 0$ in Theorem 3; and pointwise $u_0 \not\equiv 0$ vs a.e.-nonzero $u_0$ in Theorem 2) are documented with compiling Lean 4 counterexamples under standard Lean axioms and sharp repaired declarations in [Formalization Notes](#formalization-notes).

Statement discrepancies and mutually inconsistent hypotheses identified in
`paper-Final.tex` (*Asymptotic regimes of an integro-difference
equation with discontinuous kernel*, Omar Abdul Halim and Mohammad El Smaily, `arXiv:2207.12277v1`)
are recorded below with their exact source locations, mathematical explanations, compiling Lean 4
counterexamples under standard Lean axioms, and sharp repaired definitions and theorems.

---

### 1a. Omitted leftmost piece $i = 0, j = 0$ ($\Omega_0 = (-a, a_1)$) in `(H1)` (Section 1, , lines 76–79)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, hypothesis `(H1)` (, lines 76–79).
2. **Mathematical explanation**: Line 78 partitions $\Omega = (-a, a)$ into the $n + 1$ subintervals $\Omega_0 = (-a, a_1)$, $\Omega_i = (a_i, a_{i+1})$ ($1 \le i \le n - 1$), and $\Omega_n = (a_n, a)$, yet line 79 states only that *"k is continuous on each $\Omega_i \times \Omega_j$ for $1 \le i, j \le n$,"* omitting $i = 0$ and $j = 0$ (and the no-jump case $n = 0$). On $\Omega = (-2, 2)$ with $a_1 = 1$, $\delta = 1/2$, $\Lambda = 2$, the bounded kernel
   $$k(x, y) = \begin{cases} 1, & x > 1 \text{ and } y > 1, \\ 2, & y \in V \text{ and } (x \le 1 \text{ or } y \le 1), \\ 1, & \text{otherwise} \end{cases}$$
   (where $V \subset [0, 1)$ is a Vitali non-measurable set) satisfies $\delta < k \le \Lambda$ everywhere and is constant ($= 1$) on $\Omega_1 \times \Omega_1 = (1, 2)^2$, yet $k$ is discontinuous on $\Omega_0 \times \Omega_0 = (-2, 1)^2$ and non-measurable on every slice $k(x, \cdot)$ for $x \in (-2, 1)$, so $\mathcal{T}$ and $\mathcal{T}_0$ are not well-defined. Indexing rectangles uniformly over `Fin (n + 1)` ($0 \le i, j \le n$) includes $\Omega_0$ and covers $n = 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_1a_piecewise_continuity_gap`
4. **Sharp repaired definitions & lemmas** (`Papers/arxiv_2207_12277/Defs.lean`):
   - `Papers.arxiv_2207_12277.partitionEndpoint`
   - `Papers.arxiv_2207_12277.partitionInterval`
   - `Papers.arxiv_2207_12277.IsPiecewiseContinuousKernel`
   - `Papers.arxiv_2207_12277.aestronglyMeasurable_uncurry_of_isPiecewiseContinuousKernel`
   - `Papers.arxiv_2207_12277.memLp_kernel_of_isPiecewiseContinuousKernel`

---

### 1b. Unspecified slice measurability of $k(x, \cdot)$ along interface lines $x = a_i$ in `(H1)` (Section 1, , lines 76–79, and , line 88)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, hypothesis `(H1)` (, lines 76–79) and operator definition `\eqref{define.T}` (, line 88).
2. **Mathematical explanation**: Even after indexing all open rectangles $\Omega_i \times \Omega_j$ ($0 \le i, j \le n$), continuity on those open rectangles and uniform bounds $(\delta, \Lambda]$ do not constrain $k$ on the measure-zero interface lines $\bigcup_i (\{a_i\} \times \Omega)$. On $\Omega = (-1, 1)$ with $n = 1$, $a_1 = 0$, $\delta = 1/2$, $\Lambda = 2$, the kernel
   $$k(x, y) = \begin{cases} 2, & x = 0 \text{ and } y \in V, \\ 1, & \text{otherwise} \end{cases}$$
   (with $V \subset [0, 1)$ Vitali non-measurable) satisfies $\delta < k \le \Lambda$ everywhere and is continuous ($= 1$) on every open rectangle $\Omega_i \times \Omega_j$ ($0 \le i, j \le 1$), yet $k(0, \cdot)$ is not Lebesgue measurable on $(-1, 1)$, so pointwise evaluation of $\mathcal{T}(u)(0)$ in `\eqref{define.T}` and Lemma 1 is undefined. Including `∀ x ∈ Set.Ioo (-a) a, AEStronglyMeasurable (k x) (omegaMeasure a)` in `(H1)` ensures pointwise evaluation of $\mathcal{T}(u)(x)$ is well-defined at every $x \in (-a, a)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_1b_slice_measurability_missing`
4. **Sharp repaired definition** (`Papers/arxiv_2207_12277/Defs.lean`):
   - `Papers.arxiv_2207_12277.IsPiecewiseContinuousKernel`

---

### 2. Two-sided differentiability at $0$ is incompatible with $F = 0$ on $(-\infty, 0)$ and $r_0 = F'(0) > 1$ (Section 1, , , lines 82–84)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, hypothesis `(H3)` (, , lines 82–84).
2. **Mathematical explanation**: Hypothesis `(H3)` assumes simultaneously that $F(x) = 0$ for all $x < 0$, that *"F [is] differentiable at $0$"*, and that $r_0 := F'(0) > 1$. Any function $F : \mathbb{R} \to \mathbb{R}$ vanishing on $(-\infty, 0)$ that has a two-sided derivative at $0$ must satisfy $F(0) = \lim_{t \to 0^-} F(t) = 0$ and hence $F'(0) = \lim_{t \to 0^-} \frac{F(t) - F(0)}{t} = 0$, making `(H3)` unsatisfiable under two-sided differentiability. Everywhere in Section 2 (specifically the proofs of Theorem  at line 322 and Theorem  at lines 392–395), only the right-hand derivative $F'_+(0) = r_0$ (`HasDerivWithinAt F r₀ (Set.Ici 0) 0`) is used.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_2_no_two_sided_deriv_at_zero`
4. **Sharp repaired definitions** (`Papers/arxiv_2207_12277/Defs.lean`):
   - `Papers.arxiv_2207_12277.IsSublinearGrowth`
   - `Papers.arxiv_2207_12277.IsGrowthNonlinearity`

---

### 3. Conflicting hypotheses `(H3)` ($r_0 > 1$) and $r_0 \le 1$ in Corollary 1 (Section 1, , lines 158–164)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, Corollary  (lines 158–164).
2. **Mathematical explanation**: Corollary 1 states *"Suppose that $F$ and $k$ satisfy the assumptions (H1), (H2), (H3) and the additional assumption (mortality). Assume furthermore that $F(0) = 0$ and $r_0 \le 1$."* Since `(H3)` defines $r_0 := F'(0) > 1$ (`\eqref{r0}`, line 83), assuming both `(H3)` and $r_0 \le 1$ is inconsistent. Omitting only $r_0 > 1$ from `(H3)` while retaining strict monotonicity on $[0, \infty)$, vanishing on $(-\infty, 0)$, $F'_+(0) = r_0$, and strict sublinearity $F(u)/u < F(v)/v$ for $0 < v < u$ (`IsSublinearGrowth F r₀`) yields the intended extinction corollary for $r_0 \le 1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_3_r0_theorem_hypotheses_inconsistent`
4. **Sharp repaired theorem & witness** (`Papers/arxiv_2207_12277/Convergence.lean`, `Witnesses.lean`):
   - `Papers.arxiv_2207_12277.r0_theorem`
   - `Papers.arxiv_2207_12277.witness_r0_theorem`

---

### 4. Global continuity of $F$ in `(H2)` is incompatible with $F = 0$ on $(-\infty, 0)$ and $F(0) > 0$ in Theorem 3 (Section 1, , lines 173–179)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, Theorem  (lines 173–179), referencing `(H2)` (, line 80) and `(H3)` (, line 82).
2. **Mathematical explanation**: Theorem 3 assumes simultaneously `(H2)` (global continuity of $F$ on $\mathbb{R}$), `(H3)` ($F(x) = 0$ for $x < 0$), and $F(0) > 0$. Continuity of $F$ from the left forces $F(0) = \lim_{x \to 0^-} F(x) = 0$, contradicting $F(0) > 0$. Relaxing `(H2)` in the $F(0) > 0$ regime to right-half-line continuity `ContinuousOn F (Set.Ici 0)` together with uniform bounds $0 \le F(x) \le M$ (`IsBoundedRightContinuousNonneg F M`) preserves all arguments in the paper and accommodates concrete models such as shifted Beverton–Holt growth `bevertonHoltFn b r₀` with $b > 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_4_H2_continuity_incompatible_with_F0_pos`
4. **Sharp repaired definition, theorem & witness** (`Papers/arxiv_2207_12277/Defs.lean`, `Properties.lean`, `Convergence.lean`, `Witnesses.lean`):
   - `Papers.arxiv_2207_12277.IsBoundedRightContinuousNonneg`
   - `Papers.arxiv_2207_12277.isStationarySolution_of_tendsto_ideOp_iterate`
   - `Papers.arxiv_2207_12277.case_F_zero_pos`
   - `Papers.arxiv_2207_12277.witness_case_F_zero_pos`

---

### 5. Pointwise $u_0 \not\equiv 0$ is insufficient in Theorem 2 when $u_0 = 0$ almost everywhere (Section 1, , lines 166–171)

1. **Source location**: `paper-Final.tex` (`arXiv:2207.12277v1`), Section 1, Theorem  (lines 166–171) and Section 2 proof line 422 (`\eqref{bound}`).
2. **Mathematical explanation**: Theorem 2 states $u_0 \in X$, $u_0 \ge 0$, $u_0 \not\equiv 0$, without distinguishing pointwise non-vanishing (used for stationary solutions in Lemma 1, line 190) from nontriviality in $L^2(\Omega)$. If $u_0 \not\equiv 0$ is interpreted pointwise (for example, $u_0(0) = 1$ and $u_0(x) = 0$ for $x \ne 0$ on $\Omega = (-1, 1)$ with `twoPatchKernel 1 2` and `bevertonHoltFn 0 2`), then $u_0 \in X$, $u_0 \ge 0$, and $u_0(0) \ne 0$, while `(H1)`–`(H3)`, $F(0) = 0$, and $\lambda_0 > 1$ all hold; however $u_0 = 0$ almost everywhere, so $0 < \delta \int_\Omega F(u_0(y))\,dy$ in `\eqref{bound}` fails and every iterate $u_{n+1} = \mathcal{T}^{n+1}(u_0)$ vanishes identically, contradicting convergence to a positive stationary state. Interpreting $u_0 \not\equiv 0$ in $L^2(\Omega)$ (`¬ u₀ =ᵐ[omegaMeasure a] 0`) restores `\eqref{bound}` and completes Theorem 2.
3. **Compiling Lean counterexample** (`Papers/arxiv_2207_12277/Witnesses.lean`):
   - `Papers.arxiv_2207_12277.erratum_pointwise_nonzero_u0_counterexample`
4. **Sharp repaired theorem & witness** (`Papers/arxiv_2207_12277/Convergence.lean`, `Witnesses.lean`):
   - `Papers.arxiv_2207_12277.nonzero_equilibrium`
   - `Papers.arxiv_2207_12277.witness_nonzero_equilibrium`

---

### Formalization Notes on Internal Proofs

Several steps in the paper's internal proofs are formalized more directly without altering or weakening any theorem statements:

- **Spectral radius lower bound** (`Spectrum.lean`, lines 127–131 of source): The printed calculation `r₀^n δ^n (|Ω|/|Ω|)^{n+1} = r₀^n δ^n |Ω|^n` in Proposition 1 contains a typographical slip; `lower_estimate_gelfandRadius_ideLinearOp` establishes `r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp ...)` directly from positivity, monotonicity on `Lp.const`, and solid $L^2$ norms.
- **Lemma 3** (, line 249): The assumption $\{f_n\} \subset C(J)$ is unused by the finite-subcover compactness argument and is omitted (`isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn` strictly generalizes Lemma 3).
- **Lemma 4** (, lines 258–282): The source proof claims that continuity of $k$ on open rectangles $\Omega_i \times \Omega_j$ extends continuously to closures $\overline{D \times B_{ij}}$ (which need not hold for arbitrary bounded piecewise-continuous kernels); `Properties.lean` instead proves uniform $L^1$ continuity $x \mapsto \int_{-a}^a |k(x, y) - k(x_0, y)|\,dy \to 0$ on compact subintervals $D \subset \Omega_i$ directly via dominated convergence.
- **Lemma 5 & Lemma 6** (, , lines 285–313): Formalizations record the implicit nonnegativity/monotonicity/measurability conditions (`0 ≤ δ`, `Monotone F`, integrability) and run $L^2$ dominated convergence from $n \ge 1$ so arbitrary `AEStronglyMeasurable` initial data $u_0$ are handled.
- **Lemma 2** (, lines 194–215): The source proof takes $\alpha_{ij} = \inf\{\alpha > 0 : \alpha u \ge v \text{ on } A_{ij}\}$ on open subintervals $A_{ij} = B_i \cap C_j$ and asserts infimum attainment at an interior point $x_{ij} \in A_{ij}$ (which need not occur on open intervals); `le_of_ideOp_sub_super_aestronglyMeasurable` avoids attainment via `α₀ = sSup ((fun x ↦ v x / u x) '' Set.Ioo (-a) a)` and a direct contradiction against `α₀ > 1` using boundedness $v \le 2a \Lambda M$ and strict sublinearity $F(\alpha_0 u) < \alpha_0 F(u)$.
- **Theorem 3 initial-data generalization**: Because $\mathcal{T}(u_0) \ge 0$ unconditionally when $F \ge 0$ and $k > 0$, `case_F_zero_pos` omits the unused assumptions $u_0 \ge 0$ and $u_0 \not\equiv 0$ (strictly generalizing Theorem 3).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2207_12277/Defs.lean` | 834 |
| `Papers/arxiv_2207_12277/Spectrum.lean` | 334 |
| `Papers/arxiv_2207_12277/Properties.lean` | 949 |
| `Papers/arxiv_2207_12277/Convergence.lean` | 717 |
| `Papers/arxiv_2207_12277/Witnesses.lean` | 894 |
| `Papers/arxiv_2207_12277.lean` | 127 |
| **Total** | **3,855** |
