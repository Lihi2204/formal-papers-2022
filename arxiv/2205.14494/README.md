# Balls and Bins — Simple Concentration Bounds (`arXiv:2205.14494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ernst Schulte-Geers and Bo Waggoner, *"Balls and Bins - Simple Concentration Bounds"* (`arXiv:2205.14494v1`).

## Formalization Notes

All items below refer strictly to the compiled source text (before `\end{document}`) of Ernst Schulte-Geers and Bo Waggoner, *"Balls and Bins - Simple Concentration Bounds"* (`arXiv:2205.14494v1`, dated `2022-05-28`, `max-loaded-bin_fin.tex`). Each entry includes a compiling Lean 4 counterexample on canonical distributions satisfying every standing hypothesis of the paper, together with a proved sharp amended statement.

### 1. Non-integer $k$ in the lower bounds of Corollary 1 and Corollary 2

- **Source location**: Section 1.1 (Corollary 1, lines 107–111; Corollary 2, lines 117–121) and Section 5 (Proofs of Corollaries, lines 477–480, 485–490) of `arXiv:2205.14494v1`.
- **Note**: Both corollaries state upper and lower bounds on $\Pr[B_m \ge k]$ *"for any $k \in [1, \infty)$"*. While the upper bounds hold for all real $k \ge 1$ (`Papers.arxiv_2205_14494.cor_rho_tail_upper`, `Papers.arxiv_2205_14494.cor_rho_phase_upper`), the lower-bound proof at line 479 invokes Theorem 1 at $\lceil k \rceil$ and claims that the right-hand side is decreasing in $k$ *"because $\rho_{m, k}$ is increasing in $k$"*. In fact, $\rho_{m, k} = m \|p\|_k / k$ is strictly decreasing in $k$ (`Papers.arxiv_2205_14494.ballsBinsRho_strictAnti`), and $\{B_m \ge k\} = \{B_m \ge \lceil k \rceil\}$ compares against $\operatorname{Bin}(m, \|p\|_{\lceil k \rceil})$ rather than $\operatorname{Bin}(m, \|p\|_k)$. Consequently, for non-integer $k \in (1, 2)$, $\lceil k \rceil = 2$ and $\Pr[B_m \ge k] \le \binom{m}{2} \|p\|_2^2$ can be strictly smaller than the stated lower bound even when $\rho_{m, k}$ is arbitrarily large.
- **Lean counterexamples**:
  - `Papers.arxiv_2205_14494.erratum_rho_tail_lower_noninteger_counterexample` (`TailCorollaries.lean`): On uniform bins of size $n = 16 \ge 2$ with $m = 4 \ge 1$ balls and $k = 11 / 10 \in [1, \infty)$, we have $\rho_{4, 11/10} > 5/2 > 1$, yet $\Pr[B_4 \ge 11/10] = \Pr[B_4 \ge 2] \le 3/8 < 1 - \exp\bigl(-(11/10)(\rho - \ln(e\rho))\bigr)$.
  - `Papers.arxiv_2205_14494.erratum_rho_phase_lower_noninteger_counterexample` (`TailCorollaries.lean`): On uniform bins of size $n = 256 \ge 2$ with $m = 12 \ge 1$ balls, $k = 101/100 \in [1, \infty)$, and $\delta = 1/2 \in (0, 1)$, we have $\rho_{12, 101/100} > 10 \ge \max\{e^2, 2\ln(\delta^{-1/k})\}$, yet $\Pr[B_{12} \ge 101/100] \le 33/128 < 1/2 = 1 - \delta$.
- **Amended statements**:
  - The underlying binomial Chernoff bound `Papers.arxiv_2205_14494.binomial_lt_chernoff_rho` holds for all real $k \ge 1$.
  - Both lower bounds hold for all integer $k \ge 1$: `Papers.arxiv_2205_14494.cor_rho_tail_lower_nat` and `Papers.arxiv_2205_14494.cor_rho_phase_lower_nat`.
  - For real $k \ge 1$, the ceiling-adjusted bound `Papers.arxiv_2205_14494.cor_rho_tail_lower_ceil` holds under $1 < \rho_{m, \lceil k \rceil}$. (Note that Corollary 3 and Corollary 4 are unaffected and hold unconditionally as stated.)

### 2. Missing factor of $e$ in the uniform $m = n \ln n$, $k = \ln n$ calculation

- **Source location**: Section 1.1, uniform-distribution applications bullet 3 (line 204) of `arXiv:2205.14494v1`.
- **Note**: Line 204 states that for the uniform distribution on $n$ bins, *"if $m = n \log(n)$, then for $k = \log(n)$ we have $\rho_{m,k} = 1$ exactly."* However, $\|p\|_k = n^{1/k} / n$, so at $k = \ln n$ ($n \ge 2$) we have $n^{1/\ln n} = e$ and $\|p\|_{\ln n} = e / n$, yielding
  $$\rho_{n \ln n,\, \ln n} = \frac{(n \ln n)(e / n)}{\ln n} = e \neq 1.$$
  Note that the immediately following calculation in bullet 4 (lines 205–207, stating $k^* \le e m / n$ for $m \ge n \ln n$) has the correct factor of $e$ and holds unconditionally (`Papers.arxiv_2205_14494.criticalLoad_uniformSimplex_le_of_mul_log_le`).
- **Lean counterexample**: `Papers.arxiv_2205_14494.erratum_uniform_log_rho_ne_one` (`TailCorollaries.lean`) proves `((n : ℝ) * Real.log n) * loadNorm (uniformSimplex n) (Real.log n) / Real.log n = Real.exp 1 ≠ 1` for every $n \ge 2$, as well as the concrete integer-parameter check `ballsBinsRho 16 (uniformSimplex 8) (Real.log 8) ≠ 1`.

### 3. Missing minus sign in the exponent of the spike-distribution lower bound

- **Source location**: Section 5.1, proof of Proposition 3 part (2) (line 566) of `arXiv:2205.14494v1`.
- **Note**: For $a \in (0, 1)$ and the two-regime distribution $p = \bigl(a, \tfrac{1-a}{n-1}, \dots, \tfrac{1-a}{n-1}\bigr)$ on $n \ge 2$ bins, applying $q_k(t) e^{-t} \ge e^{-t^k / k!}$ to the $n - 1$ tail bins in the Flajolet integral yields the exponent $-\tfrac{(1-a)^k t^k}{(n-1)^{k-1} k!}$. Line 566 omits the minus sign and prints
  $$\mathbb{E}[T_k] \ge \int_0^\infty q_k(a t) e^{-a t} \exp\!\left(\frac{(1-a)^k t^k}{(n-1)^{k-1} k!}\right) dt.$$
  With the positive sign in the exponent, the integrand strictly exceeds the Flajolet integrand pointwise on $(0, \infty)$ and diverges to $+\infty$ as $t \to \infty$, so its Lebesgue integral is $\infty$ rather than a lower bound on the finite expectation $\mathbb{E}[T_k]$.
- **Lean counterexample**: `Papers.arxiv_2205_14494.erratum_spikeSimplex_pos_exp_counterexample` (`WaitTimeAsymptotics.lean`) proves, for every $n \ge 2$, $k \ge 2$, and $a \in (0, 1)$ (and concretely at $n = 2, k = 2, a = 1/2$), that the printed integrand strictly dominates the Flajolet integrand everywhere on $(0, \infty)$, has Lebesgue integral `⊤`, and satisfies $\mathbb{E}[T_k] < \int_0^T g_{\mathrm{bad}}(t)\,dt$ for a finite threshold $T > 0$.
- **Formalized statement**: `Papers.arxiv_2205_14494.integral_waitTime_spikeSimplex_ge_corrected` (`WaitTimeAsymptotics.lean`) restores the minus sign in the exponent, from which `Papers.arxiv_2205_14494.tendsto_integral_waitTime_spikeSimplex`, `Papers.arxiv_2205_14494.tendsto_loadNorm_mul_waitTime_spikeSimplex`, and `Papers.arxiv_2205_14494.prop_expected_wait_sharpness` recover the intended limit $\mathbb{E}[T_k] \to k / a$ and upper-bound sharpness.

### 4. Remainder order in the large-$k$ asymptotic expansion of $c_k$

- **Source location**: Section 5.1, large-$k$ asymptotic formula for $c_k$ (line 571) of `arXiv:2205.14494v1`.
- **Note**: Line 571 displays
  $$c_k = \frac{k}{e}\left(1 + \frac{1}{2}\frac{\log(2\pi k)}{k} - \frac{\gamma}{k} + O\!\left(\frac{1}{k^2}\right)\right).$$
  While the logarithmic expansion $\ln(e c_k / k) = \frac{\ln(2\pi k)}{2k} - \frac{\gamma}{k} + O(1/k^2)$ holds (`Papers.arxiv_2205_14494.log_waitTimeConst_asymptotic`), exponentiating $\exp(x) = 1 + x + x^2/2 + \cdots$ introduces the positive quadratic term $\frac{(\ln(2\pi k))^2}{8 k^2}$, which grows faster than $1 / k^2$. Consequently,
  $$k^2 \left(\frac{e c_k}{k} - \left(1 + \frac{\ln(2\pi k)}{2k} - \frac{\gamma}{k}\right)\right) \longrightarrow +\infty \quad (k \to \infty),$$
  so the remainder in parentheses is not $O(1/k^2)$ (and equivalently $c_k - \frac{k}{e}\bigl(1 + \frac{\ln(2\pi k)}{2k} - \frac{\gamma}{k}\bigr)$ is not $O(1/k)$).
- **Lean counterexamples**: `Papers.arxiv_2205_14494.erratum_waitTimeConst_asymptotic_tendsto_atTop`, `Papers.arxiv_2205_14494.erratum_waitTimeConst_asymptotic_not_isBigO`, `Papers.arxiv_2205_14494.erratum_waitTimeConst_asymptotic_unscaled_not_isBigO`, and `Papers.arxiv_2205_14494.erratum_waitTimeConst_asymptotic_counterexample` (`WaitTimeAsymptotics.lean`).
- **Amended statements**: `Papers.arxiv_2205_14494.log_waitTimeConst_asymptotic` establishes the exact $O(1/k^2)$ remainder on $\ln(e c_k / k)$, and `Papers.arxiv_2205_14494.waitTimeConst_asymptotic_corrected` proves the sharp relative remainder $O\bigl((\ln k)^2 / k^2\bigr)$ in the expansion of $e c_k / k$ (while `Papers.arxiv_2205_14494.div_exp_one_lt_waitTimeConst` proves $c_k > k/e$ for all $k \ge 1$).

## Source & Attribution

- **Title**: *Balls and Bins - Simple Concentration Bounds*
- **Authors**: Ernst Schulte-Geers, Bo Waggoner
- **Copyright**: Copyright © 2022 Ernst Schulte-Geers and Bo Waggoner (retained by the authors under the Creative Commons license below; no separate copyright line appears in `max-loaded-bin_fin.tex`).
- **Source**: [https://arxiv.org/abs/2205.14494](https://arxiv.org/abs/2205.14494) (`arXiv:2205.14494v1`, math.PR, dated `2022-05-28`; compiled LaTeX source at `max-loaded-bin_fin.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided on an "as-is" basis without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2205_14494/*.lean` and `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, theorems, proofs, and repaired statements into Lean 4 and documenting four compiled-source statement discrepancies.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** mathematical definition, fact, lemma, proposition, theorem, corollary, sharpness limit, and large-$k$ asymptotic calculation in Sections 1, 2, 3, 5, and 6 of `arXiv:2205.14494v1` (`max-loaded-bin_fin.tex`):

- **Section 4 (Illustrations)**: Presents empirical Monte Carlo simulation plots (PGF figures comparing observed collision frequencies against Theorem 1 bounds) rather than formal theorems, so it lies outside formal proof scope.
- **Compiled-source discrepancies**: Four statements in `arXiv:2205.14494v1` require minor domain/constant repairs (non-integer $k$ in the lower bounds of Corollary 1 and Corollary 2, the missing factor of $e$ at line 204, the missing minus sign in the exponent at line 566, and the $O(1/k^2)$ remainder at line 571). Each is accompanied by a formal Lean counterexample on the paper's canonical probability models and a proved sharp amended statement in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source section / labels | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2205_14494/Defs.lean) | Sec. 1 (lines 70–78, 89–90, 104), Sec. 3 (`B_m^{q,j}`), Sec. 6 | `Papers.arxiv_2205_14494.binLoad`, `maxLoadIn`, `maxLoad`, `maxLoadFrom`, `maxLoadSet`, `waitTime`, `waitTimeSet`, `canonicalBallsMeasure`, `canonicalPMFMeasure`, `hasLaw_binLoad_multinomialMeasure`, `measureReal_waitTime_le_eq_maxLoad` |
| [`LoadNorm.lean`](Papers/arxiv_2205_14494/LoadNorm.lean) | Sec. 1 (Eq. (1), $k^*$), Sec. 1.1 ($m^*$, uniform $p$), Sec. 6 | `Papers.arxiv_2205_14494.uniformSimplex`, `loadNormIn`, `loadNorm`, `pmfLoadNorm`, `ballsBinsRho`, `criticalBalls`, `criticalLoad`, `ballsBinsRho_criticalLoad_eq_one`, `tendsto_pmfLoadNorm_exhaustion` |
| [`UpperBound.lean`](Papers/arxiv_2205_14494/UpperBound.lean) | Sec. 2 (Proposition 1), Sec. 6(1) | `Papers.arxiv_2205_14494.collisionCountIn`, `collisionCount`, `integral_collisionCount_eq`, `prop_collision_upper`, `measureReal_maxLoadIn_ge_le` |
| [`LowerBound.lean`](Papers/arxiv_2205_14494/LowerBound.lean) | Sec. 3 (Fact 1, Lemma 1, Lemma 2, Proposition 2) | `Papers.arxiv_2205_14494.binomial_real_Iic_eq_neg_binom_sum`, `twoBinLoadNormSimplex`, `binomial_loadNorm_le_maxLoad_finTwo`, `modifySimplexAt`, `measureReal_maxLoadFrom_lt_le_modifySimplexAt`, `prop_lower_bound` |
| [`TailCorollaries.lean`](Papers/arxiv_2205_14494/TailCorollaries.lean) | Sec. 1.1 (Theorem 1, Corollary 1, Corollary 2, Corollary 3, Corollary 4, low-$\rho$ chain, uniform applications), Sec. 5 (lines 454–518) | `Papers.arxiv_2205_14494.thm_main`, `cor_rho_tail_upper`, `binomial_lt_chernoff_rho`, `cor_rho_tail_lower_nat`, `cor_rho_tail_lower_ceil`, `cor_rho_phase_upper`, `cor_rho_phase_lower_nat`, `cor_tail_bounds_upper`, `cor_tail_bounds_lower`, `cor_tail_bounds_waiting_upper`, `cor_tail_bounds_waiting_lower`, `maxLoad_low_rho_tightness`, `birthday_paradox_tail_bounds`, `ballsBinsRho_self_eq_one_iff`, `criticalLoad_uniformSimplex_le_of_mul_log_le`, plus `erratum_rho_tail_lower_noninteger_counterexample`, `erratum_rho_phase_lower_noninteger_counterexample`, `erratum_uniform_log_rho_ne_one` |
| [`ExpectedWait.lean`](Papers/arxiv_2205_14494/ExpectedWait.lean) | Sec. 1.1 (Corollary 5), Sec. 5.1 (lines 527–564) | `Papers.arxiv_2205_14494.hasSum_binomial_real_lt_eq`, `cor_expected_wait`, `expTrunc`, `exp_neg_div_factorial_le_expTrunc_mul_exp`, `integral_natCast_waitTime_eq_flajolet`, `waitTimeConst`, `waitTimeConst_eq_factorial_mul_gamma`, `loadNorm_mul_integral_waitTime_ge`, `loadNorm_mul_integral_waitTime_le`, `tendsto_loadNorm_mul_waitTime_uniformSimplex`, `waitTimeConst_best_possible` |
| [`WaitTimeAsymptotics.lean`](Papers/arxiv_2205_14494/WaitTimeAsymptotics.lean) | Sec. 5.1 (Proposition 3 part (2), lines 565–572) | `Papers.arxiv_2205_14494.spikeSimplex`, `integral_waitTime_spikeSimplex_ge_corrected`, `tendsto_integral_waitTime_spikeSimplex`, `tendsto_loadNorm_mul_waitTime_spikeSimplex`, `prop_expected_wait_sharpness`, `div_exp_one_lt_waitTimeConst`, `log_waitTimeConst_asymptotic`, `waitTimeConst_asymptotic_corrected`, plus `erratum_spikeSimplex_pos_exp_counterexample`, `erratum_waitTimeConst_asymptotic_*` |
| [`Generalizations.lean`](Papers/arxiv_2205_14494/Generalizations.lean) | Sec. 6 (Generalizations, lines 574–601) | `Papers.arxiv_2205_14494.measureReal_waitTimeSet_le_eq_maxLoadSet`, `restricted_bins_maxLoadIn_bounds`, `restricted_bins_prefix_bounds`, `collapsePMFToStdSimplex`, `pmf_maxLoad_univ_bounds`, `pmf_maxLoadSet_bounds` |

## Canonical Models & Non-Vacuity Witnesses

Probability distributions over finite bin sets are modeled directly by `Convexity.StdSimplex ℝ≥0 ι` with i.i.d. throws modeled on arbitrary probability spaces `(Ω, P)` via `ProbabilityTheory.iIndepFun` and `ProbabilityTheory.HasLaw` against `TauCeti.Probability.categoricalMeasure p`, specialized canonically to the product measure `canonicalBallsMeasure p` on `ℕ → ι`. Countable bin spaces use Mathlib's `PMF ι` and the infinite product `canonicalPMFMeasure p` (`Measure.infinitePi`).

Non-trivial intended-domain witnesses across the main results include:
- `Papers.arxiv_2205_14494.exists_fin3_nonuniform_simplex_witness` (`LoadNorm.lean`): non-uniform distribution `(1/2, 1/3, 1/6)` on `Fin 3` verifying `‖p‖_2^2 = 7/18` and exact critical load bounds.
- `Papers.arxiv_2205_14494.exists_pmf_infinite_support_witness` (`LoadNorm.lean`) and `exists_pmf_infinite_support_bounds_witness` (`Generalizations.lean`): geometric distribution $p(i) = 2^{-(i+1)}$ on `ℕ` with infinite support, verifying strict two-sided bounds on both $S = \{0, 1, 2\}$ and $S = \mathbb{N}$.
- `Papers.arxiv_2205_14494.exists_collision_upper_fin4_uniform_witness` and `exists_collision_upper_fin3_restricted_witness` (`UpperBound.lean`): strict positivity and nontrivial upper bounds `< 1`.
- `Papers.arxiv_2205_14494.exists_expected_wait_fin2_exact_witness` and `exists_expected_wait_fin3_nonuniform_witness` (`ExpectedWait.lean`): exact calculation $\mathbb{E}[T_2] = 5/2$ on uniform `Fin 2` and non-uniform `Fin 3` bounds for Corollary 5 and Proposition 3(1)–(2).

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2205_14494.TailCorollaries \
  --module Papers.arxiv_2205_14494.WaitTimeAsymptotics \
  --module Papers.arxiv_2205_14494.Generalizations
```
