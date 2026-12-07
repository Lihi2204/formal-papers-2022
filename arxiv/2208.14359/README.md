# Do algebraic numbers follow Khinchin's Law? (`arXiv:2208.14359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, module system) of the formal mathematical content of
**Philipp Sibbertsen, Timm Lampert, Karsten Müller, and Michael Taktikos**,
*Do algebraic numbers follow Khinchin's Law?* (`arXiv:2208.14359v1`, 2022), proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

The paper combines formal mathematical definitions, distributions, information-theoretic bounds,
ergodic continued-fraction theorems, Diophantine bounds, and explicit continued-fraction proofs
with empirical numerical tables ($\chi^2$ statistics, KLD calculations on 1000-digit truncated
expansions, finite geometric-mean measurements, and heuristic prose discussion). This
formalization covers the formal mathematical definitions, theorems, approximation-speed criteria,
and continued-fraction examples across Sections 2--6 of `arXiv:2208.14359v1`, together with
reusable metric continued-fraction foundations in
`PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw`:

- **Section 2 (Continued-fraction background, linear growth, and arithmetic means)**:
  `HasLinearPartialQuotientBound`, `HasBoundedArithmeticMeans`, the implication from bounded
  partial quotients, and explicit witnesses (`Real.tanh 1` and `Real.exp 1`) showing that linear
  partial-quotient growth does not imply bounded arithmetic means.
- **Section 3 (Gauss--Kuzmin distribution, Diophantine bounds, and truncated Gauss--Kuzmin)**:
  the Gauss--Kuzmin PMF `GenContFract.gaussKuzminProb` ($0$ at $k = 0$ and
  $-\log_2(1 - 1/(k+1)^2)$ for $k \ge 1$), normalization (`GenContFract.hasSum_gaussKuzminProb`),
  the quantitative Gauss--Kuzmin--Lévy CDF error bound $C \cdot 0.7^n$
  (`exists_levy_bound_gaussMap_Iic`),
  Liouville's and Roth's partial-quotient growth bounds (instantiated explicitly at $\sqrt[3]{2}$),
  and the truncated Gauss--Kuzmin distribution `truncGaussKuzminProb` (`P_{truncK}`) with pointwise
  and $L^1$ convergence to `GenContFract.gaussKuzminProb`.
- **Section 4 (Base-2 Kullback--Leibler divergence and approximation-speed hierarchy)**:
  base-2 KLD `discreteKLD` (bridged to Mathlib's `InformationTheory.klDiv`), Gibbs' inequality, the
  exact KLD reduction identity
  $$\mathrm{KLD}(P, P_K) - \mathrm{KLD}(P, P_{\mathrm{truncK}}) = -\log_2\!\left(1 - \log_2\!\left(\frac{2 + M}{1 + M}\right)\right) > 0,$$
  instantiation on empirical partial-quotient distributions `empiricalDigitProb` (including
  $\sqrt[3]{2}$), and Lang's classical approximation-speed predicates (`LangClassicalSpeedAt` and
  `StrongKhinchinBoundedAwayAt`).
- **Section 5 (Truncated Khinchin constants and finite geometric means)**:
  `truncKhinchinConstant` (`KC`), `truncKhinchinLogConstant`, strict positivity, strict
  monotonicity `truncKhinchinConstant M < truncKhinchinConstant N` ($1 \le M < N$), strict upper
  bound `truncKhinchinConstant M < GenContFract.khinchinConstant`, convergence
  `Tendsto truncKhinchinConstant atTop (𝓝 GenContFract.khinchinConstant)`, and finite partial-quotient
  geometric means `partialQuotientGeomMean` (`GM`).
- **Section 6 (Theorems T1--T3, Conjecture C3, Lévy refutation, and explicit Hurwitz examples)**:
  - **Theorem T1 (Khinchin's Law)**: `theoremT1_khinchinLaw` (and
    `GenContFract.ae_tendsto_freq_partialQuotient`).
  - **Theorem T2 (Khinchin's geometric-mean theorem)**: `theoremT2_khinchinGeometricMean` (and
    `GenContFract.ae_tendsto_geomMean_partialQuotient`, with $2 < K_0 < 3$).
  - **Theorem T3 (Khinchin's approximation speed)**: `theoremT3_khinchinApproximationSpeed`
    (combining `ae_frequently_convergent_err_mul_sq_mul_log_lt`,
    `GenContFract.ae_frequently_den_convergent_div_gt` for `langTrotterRatio`,
    `ae_not_strongKhinchinBoundedAwayAt`, and `ae_not_unreachableKhinchinSpeedAt`), plus
    `ae_not_hasLinearPartialQuotientBound` for Lebesgue-almost every $x \in [0, 1)$.
  - **Conjecture C3 (`UnreachableKhinchinSpeedAt`) and comparison scales**: continued-fraction
    characterizations (`unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den`,
    `unreachableKhinchinSpeedAt_iff_tendsto_langTrotterRatio`), comparison with the proposed cubic
    speed `proposedSpeedScale` (`tendsto_proposedSpeedScale_div_khinchinSpeed`,
    `unreachableKhinchinSpeedAt_of_proposedSpeedScale`), upgrading from linear growth +
    arithmetic-progression lower bound (`unreachableKhinchinSpeedAt_of_linear_growth_and_subseq`),
    refutation of Lévy's uniform $C \cdot 0.7^{n+1}$ error bound under
    `HasLinearPartialQuotientBound` (`not_levy_error_bound_point_of_hasLinearPartialQuotientBound`,
    `not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound`), unconditional proofs of
    Conjecture C3 for all quadratic irrationals (`unreachableKhinchinSpeedAt_of_isQuadraticIrrational`),
    Lambert's hyperbolic tangent continued fractions `Real.tanh (1 / m)` for $m \ge 1$
    (`tanh_one_div_eq_infEvalInt`, `unreachableKhinchinSpeedAt_tanh_one_div`), Euler's number
    `Real.exp 1` (`exp_one_eq_infEvalInt`, `unreachableKhinchinSpeedAt_exp_one`,
    `strongKhinchinBoundedAwayAt_exp_one`), and Adams' (1966) exact speed
    $B(n)^2 \log B(n) / \log \log B(n)$ for `Real.exp 1`
    (`adams_speed_lower_bound_exp_one`, `adams_speed_sharpness_exp_one`).

Experimental numerical tables (Tables 1--7 in Sections 4--6), heuristic conjectures C1--C2,
open cases of C3 (for algebraic numbers of degree $> 2$, general periods, and general classical
numbers), and external historical remarks mentioned only as background literature (Korobov's bound
for $\sqrt[3]{2}$, Mahler and Zeilberger--Zudilin on $\pi$, Zudilin on $\zeta(2)$, and
van Frankenhuysen on strong ABC) are outside the scope of the proved theorems. Conjecture C3 is
formalized as a `Prop` predicate (`UnreachableKhinchinSpeedAt`) and proved unconditionally for
the explicit classes treated in Section 6 (quadratic irrationals, $\tanh(1/m)$, and $e$).

## Module organization

| File | Paper Sections | Key Declarations |
| --- | --- | --- |
| [`LevyBound.lean`](Papers/arxiv_2208_14359/LevyBound.lean) | Section 3 | `levy_gaussMap_Iic_sub_logb_le` |
| [`TruncatedGaussKuzmin.lean`](Papers/arxiv_2208_14359/TruncatedGaussKuzmin.lean) | Sections 3--4 | `gaussKuzminMeasure`, `exists_levy_bound_gaussMap_Iic`, `truncGaussKuzminProb`, `discreteKLD`, `discreteKLD_trunc_lt_gaussKuzmin`, `liouville_algebraic_gt_div_pow`, `partialQuotient_le_of_roth`, `natDegree_minpoly_cubeRootTwo` |
| [`KhinchinConstant.lean`](Papers/arxiv_2208_14359/KhinchinConstant.lean) | Sections 5--6 | `truncKhinchinConstant`, `truncKhinchinConstant_strictMono_from_one`, `tendsto_truncKhinchinConstant`, `partialQuotientGeomMean`, `theoremT1_khinchinLaw`, `theoremT2_khinchinGeometricMean` |
| [`ApproximationSpeed.lean`](Papers/arxiv_2208_14359/ApproximationSpeed.lean) | Sections 2, 4, 6 | `LangClassicalSpeedAt`, `StrongKhinchinBoundedAwayAt`, `UnreachableKhinchinSpeedAt`, `proposedSpeedScale`, `unreachableKhinchinSpeedAt_of_proposedSpeedScale`, `theoremT3_khinchinApproximationSpeed`, `HasLinearPartialQuotientBound`, `not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound`, `unreachableKhinchinSpeedAt_of_isQuadraticIrrational`, `levy_unshifted_threshold_erratum_counterexample` |
| [`SpecialApproximationExamples.lean`](Papers/arxiv_2208_14359/SpecialApproximationExamples.lean) | Sections 2, 4, 6 | `tanh_one_div_eq_infEvalInt`, `unreachableKhinchinSpeedAt_tanh_one_div`, `tanh_two_erratum_counterexample`, `exp_one_eq_infEvalInt`, `unreachableKhinchinSpeedAt_exp_one`, `adams_speed_lower_bound_exp_one`, `adams_speed_sharpness_exp_one`, `exists_hasLinearPartialQuotientBound_not_hasBoundedArithmeticMeans` |

Reusable metric continued-fraction infrastructure proved for this paper also lives in
`PaperLib/Algebra/GeneralisedGaussKuzmin/KhinchinLaw.lean` (`GenContFract.gaussKuzminProb`,
`GenContFract.gaussKuzminPMF`, `GenContFract.khinchinConstant`,
`GenContFract.ae_tendsto_freq_partialQuotient`,
`GenContFract.ae_tendsto_geomMean_partialQuotient`,
`GenContFract.ae_tendsto_arithMean_partialQuotient_atTop`,
`GenContFract.ae_frequently_convergent_err_mul_sq_mul_log_lt`).

## Verification

All Lean 4 modules compile without warnings or `sorry` under `-DwarningAsError=true`, pass the
Lean 4 module-system and linter checks, and depend only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound` (`#print axioms` / `lake exe axioms`).

## Formalization Notes

All entries below refer strictly to the compiled source text of `arXiv:2208.14359v1` (`main.tex`, lines 1–685). Routine informal conventions (such as 1-indexed vs 0-indexed notation, base-2 logarithm conventions, or tacit positivity/non-degeneracy side conditions) are handled quietly in the formalization and are not recorded here.

---

### 1. Regular continued fraction of $\tanh(z)$ vs $\tanh(1/m)$ (Section 6)

- **Source location**: `arXiv:2208.14359v1`, Section 6 (`\section{The Role of Randomness}`), p. 9 (`main.tex`, line 601):
  > *"One good example is tanh(z) with $a_0 = z$, $a_n = z^2$, $b_n = 2n + 1$ (formula 6.1.56 of \cite{Jones}). For all natural numbers $z=m$ this is the regular continued fraction and Khinchin's speed is too fast."*
- **Note**: A regular continued fraction has unit partial numerators $a_n = 1$ for all $n \ge 1$. For any natural number $z = m \ge 2$, the continued fraction for $\tanh(m)$ with partial numerators $a_n = m^2$ has $a_n \ge 4 \ne 1$, so it is a generalized continued fraction rather than a regular continued fraction. Moreover, the regular continued fraction expansion of $\tanh(m)$ for $m \ge 2$ does not follow $[0; m, 3m, 5m, \dots]$ or $[0; 1, 3, 5, \dots]$: for $z = 2$, $\tanh(2) = (e^4 - 1)/(e^4 + 1) \in (\frac{19}{20}, 1)$, so its regular continued fraction begins $[0; 1, 26, 1, 3, 1, 42, \dots]$. Rather, the regular continued fraction with partial quotients $b_n = (2n - 1)m$ ($[0; m, 3m, 5m, 7m, \dots]$) is obtained by substituting $z = 1/m$ ($m \ge 1$) into Lambert's formula:
  $$
  \tanh\!\left(\frac{1}{m}\right) = [0; m, 3m, 5m, 7m, \dots].
  $$
  Notice also that in the 0-indexed $a_n/b_n$ convention of Jones and Thron (1980, formula 6.1.56), $\tanh(z) = \cfrac{z}{1 + \cfrac{z^2}{3 + \cfrac{z^2}{5 + \dots}}}$, i.e. $b_0 = 0, a_1 = z, b_1 = 1$, $a_n = z^2$ ($n \ge 2$), $b_n = 2n - 1$ ($n \ge 2$).
- **Formalized counterexample**: `Papers.arxiv_2208_14359.tanh_two_erratum_counterexample` in `Papers/arxiv_2208_14359/SpecialApproximationExamples.lean` proves `(Real.tanh 2).partialQuotient 0 = 1` (not `2`), `19 ≤ (Real.tanh 2).partialQuotient 1` (not `3`), and `Real.tanh 2 ≠ GenContFract.infEvalInt 0 (lambertDigits 2)`.
- **Formalized statement**: `Papers.arxiv_2208_14359.tanh_one_div_eq_infEvalInt`, `Papers.arxiv_2208_14359.partialQuotient_tanh_one_div`, and `Papers.arxiv_2208_14359.unreachableKhinchinSpeedAt_tanh_one_div` prove $\tanh(1/m) = [0; m, 3m, 5m, \dots]$ and Conjecture C3 for all $m \ge 1$.

---

### 2. Unshifted threshold $s_n = \frac{1}{K(a)\,n}$ in the refutation of Lévy's uniform error bound (Section 6)

- **Source location**: `arXiv:2208.14359v1`, Section 6 (`\section{The Role of Randomness}`), p. 9 (`main.tex`, lines 569 and 593–597):
  > *"for all algebraic numbers $a$ there exists a constant $K(a)$ with $b_n < K(a) n$ for all natural numbers $n$."*
  > *"Set in Levy's uniform error bound*
  > $$|P(x_n \le s) - \log_2(1 + s)| \le C \cdot 0.7^n$$
  > *the sequence $s_n = \frac{1}{K(a) n}$. Then $P(x_n \le s_n) = 0$ and $\frac{\log_2(1+s_n)}{0.7^n}$ is unbounded."*
- **Note**: With the paper's 1-indexed partial quotients $b_n$ ($n \ge 1$) and Gauss remainders $x_n = [0; b_n, b_{n+1}, \dots] = \frac{1}{b_n + x_{n+1}}$, the hypothesis $b_n < K n$ only guarantees $b_n + x_{n+1} < K n + 1$, whence $x_n > \frac{1}{K n + 1}$ rather than $x_n > \frac{1}{K n}$ (unless $K \in \mathbb{Z}$, where $b_n < K n$ forces $b_n \le K n - 1$ and $b_n + x_{n+1} < K n$). For instance, at $n = 1$ ($0$-indexed $0$), the golden ratio with $K = \frac{3}{2}$ satisfies $x_1 = \frac{\sqrt{5}-1}{2} \le \frac{2}{3} = \frac{1}{K \cdot 1}$. Moreover, the discrepancy occurs infinitely often for any non-integer real $K > 1$: taking $K = \frac{3}{2}$ and $a = [0; 1, 1, 4, 1, 7, 1, \dots]$ with $b_{2m+1} = 3m + 1$ and $b_{2m+2} = 1$ gives $b_k < \frac{3}{2} k$ for all $k \ge 1$, yet $x_{2m+2} > \frac{1}{2}$ and $x_{2m+1} = \frac{1}{3m + 1 + x_{2m+2}} < \frac{1}{\frac{3}{2}(2m + 1)}$ for every $m \ge 0$, so $x_n \le s_n$ and the empirical frequency $P_n(s_n)$ is strictly positive infinitely often (and equals $1$ at $n = 1$).
- **Formalized counterexample**: `Papers.arxiv_2208_14359.levy_unshifted_threshold_erratum_counterexample` in `Papers/arxiv_2208_14359/ApproximationSpeed.lean` constructs `a = GenContFract.infEvalInt 0 altDigits` (`a_{2m+1} = 3m + 1`, `a_{2m+2} = 1`) and `K = 3 / 2`, proving `Irrational a`, `0 < K`, `∀ m, a.partialQuotient m < K * (m + 1)`, `empiricalPrefixProb a 0 (1 / (K * 1)) = 1`, and `∀ m, completeQuotRem a (2 * m) < 1 / (K * (2 * m + 1)) ∧ 0 < empiricalPrefixProb a (2 * m) (1 / (K * (2 * m + 1)))`.
- **Formalized statement**: Shifting the threshold to $s_n = \frac{1}{K(a) n + 1}$ (`1 / (K * (n + 1) + 1)` in 0-indexed Lean) gives `completeQuotRem a m > s_n` for all $0 \le m \le n$ and hence `empiricalPrefixProb a n s_n = 0` (`Papers.arxiv_2208_14359.empiricalPrefixProb_eq_zero_of_hasLinearPartialQuotientBound`), yielding the full refutation of Lévy's uniform error bound for every real $K > 0$ (`Papers.arxiv_2208_14359.not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound`).

## Source & Attribution

- **Title**: *Do algebraic numbers follow Khinchin's Law?*
- **Authors / Creators**: Philipp Sibbertsen, Timm Lampert, Karsten Müller, Michael Taktikos
- **Source & Identifier**: [`arXiv:2208.14359v1`](https://arxiv.org/abs/2208.14359) (`arXiv:2208.14359v1`, arXiv math.NT, 2022)
- **Copyright**: Copyright © 2022 Philipp Sibbertsen, Timm Lampert, Karsten Müller, Michael Taktikos (retained under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The underlying work is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification Notice**: The Lean 4 formalization modules, and `README.md` in this
  directory are an AI-generated adapted work translating and formalizing the mathematical definitions,
  statements, and proofs of `arXiv:2208.14359v1` into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or arXiv of this formalization or any
  derived artifacts is implied.
