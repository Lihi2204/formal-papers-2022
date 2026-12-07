# Conditioned Limit Structure of the Markov Branching Process Without Finite Second Moment (`arXiv:2201.01941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Azam A. Imomov's paper *"On conditioned limit structure of the Markov branching process without finite second moment"* (`arXiv:2201.01941v1`, `main.tex`). Every counterexample and amended theorem cited below compiles inside `namespace Papers.arxiv_2201_01941` under standard Lean axioms.

### 1. Eq. (2.11) Integrand Numerator Sign (`main.tex` line 428)

- **Printed statement**: Under $a \ne 0$, Eq. (2.11) prints
  $$\int_0^q \frac{|\ln \beta| \cdot x - f(q - x)}{x f(q - x)}\,dx = \ln \frac{q}{\mathcal{A}(0)} < \infty.$$
- **Note**: Because $f$ is strictly convex on $[0, 1]$ with $f(q) = 0$ and $f'(q) = -|\ln \beta| < 0$, we have $f(q - x) > |\ln \beta| x > 0$ for all $x \in (0, q)$. Consequently, the printed numerator $|\ln \beta| x - f(q - x)$ is strictly negative on $(0, q)$, making the printed integral equal to $-\ln(q / \mathcal{A}(0)) < 0$ (since $0 < \mathcal{A}(0) < q$).
- **Counterexample & repair** ([AuxiliaryAsymptotics.lean](Papers/arxiv_2201_01941/AuxiliaryAsymptotics.lean)):
  - `eq_2_11_sign_counterexample` evaluates the printed integral on the subcritical binary process `binaryMBPRates 2 1` ($q = 1$, $\mathcal{A}(0) = 1/2$), showing it equals $-\ln 2 < 0$ rather than $\ln(q / \mathcal{A}(0)) = \ln 2 > 0$.
  - `integral_mbpAsymptoticFactor_zero_eq_log` proves the true sign-corrected identity with numerator $f(q - x) - |\ln \beta| x$.

### 2. Lemma 2(i), Eq. (2.13) Boundary Value at $s = q$ (`main.tex` lines 452–458)

- **Printed statement**: Lemma 2 asserts Eq. (2.13),
  $$\frac{\partial R(t; s)}{\partial s} = \frac{f'(q)}{f(s)} \mathcal{A}(t; s) \beta^t (1 + o(1)) \quad \text{as } t \to \infty,$$
  for all $0 \le s < 1$ when $a \ne 0$.
- **Note**: In the supercritical regime ($a > 0$), the extinction probability $q \in (0, 1)$ lies in $[0, 1)$. At $s = q$, both $f(q) = 0$ and $\mathcal{A}(t; q) = R(t; q) / \beta^t = 0$, whereas $\partial_s R(t; q) = -\partial_s F(t; q) = -\beta^t \ne 0$ for every $t \ge 0$.
- **Counterexample & repair** ([LocalReturnLimits.lean](Papers/arxiv_2201_01941/LocalReturnLimits.lean)):
  - `lemma2_noncritical_counterexample_at_extinctionProb` witnesses `binaryMBPRates 1 2` ($a = 1 > 0$, $q = 1/2$, $\beta = e^{-1}$), proving $\partial_s R(t; q) = -e^{-t} \ne 0$ for all $t \ge 0$ while the right-hand formula vanishes.
  - `lemma2_noncritical` proves Eq. (2.13) on the sharp domain $s \in [0, 1) \setminus \{q\}$.

### 3. Theorem 5, Eq. (3.3) Scale-Invariance (`main.tex` lines 623–624)

- **Printed statement**: Theorem 5 states that Eq. (3.3),
  $$\mathbf{M}(F(t; s)) = \beta^t \mathbf{M}(s) + \mathbf{M}(F(t; 0)),$$
  has a unique solution that is a power series with non-negative coefficients on $0 \le s < q$.
- **Note**: Eq. (3.3) is linear and homogeneous in $\mathbf{M}$: if $\mathbf{M}(s) = \sum_{j=1}^\infty \mu_j s^j$ solves Eq. (3.3), then any non-negative scalar multiple $c\,\mathbf{M}(s)$ ($c \ge 0$) is also a non-negative-coefficient power series solution on $[0, q)$. Thus uniqueness holds up to a positive multiplicative constant (corresponding to fixing $\mu_1 = 1$, i.e., $c_1 = 1$).
- **Counterexample & repair** ([LambdaInvariance.lean](Papers/arxiv_2201_01941/LambdaInvariance.lean)):
  - `theorem5_strict_uniqueness_counterexample` exhibits `mbpRatioLimit (binaryMBPRates 2 1)` and `2 * mbpRatioLimit (binaryMBPRates 2 1)` as distinct non-negative power series solutions on $[0, q)$ differing at $s = 1/2$.
  - `theorem5_uniqueness_upto_const` and `eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure` prove uniqueness up to a multiplicative constant $c_1$ (fixing $c_1 = \mu_1$).

### 4. Section 3 Conditioned Finite-Extinction Transition Probabilities (`main.tex` lines 753–757)

- **Printed statement**: The prose in Section 3 asserts that $\widetilde{P}_{ij}(t) = \mathbb{P}_i\{Z(t) = j \mid t < \mathcal{H} < \infty\}$ satisfies the Chapman–Kolmogorov equation (1.1) and the branching property (1.2).
- **Note**: Conditioning on $t < \mathcal{H} < \infty$ causes both identities to fail:
  1. For the branching property (1.2), $\widetilde{P}_{10}(t) = 0$ for all $t \ge 0$, so $\sum_{j_1 + j_2 = 1} \widetilde{P}_{1 j_1}(t) \widetilde{P}_{1 j_2}(t) = 0$, whereas $\widetilde{P}_{21}(t) > 0$ for $t > 0$.
  2. For the Chapman–Kolmogorov equation (1.1), the normalization denominator $q^k - P_{k0}(t - u)$ depends on the intermediate state $k$; for example, on `binaryMBPRates 2 1` ($q = 1$, $c := P_{10}(1) \in (0, 1)$) at $u = 1, t = 2$, $1 - P_{k0}(1) = 1 - c^k < k(1 - c)$ for $k \ge 2$ makes $\widetilde{P}_{1k}(1)\widetilde{P}_{k1}(1) = \frac{P_{1k}(1)}{1 - c}\frac{k c^{k-1} P_{11}(1)}{1 - c^k} > \frac{P_{1k}(1) c^{k-1} P_{11}(1)}{(1 - c)^2}$, yielding the strict inequality $\widetilde{P}_{11}(2) < \sum_{k=0}^\infty \widetilde{P}_{1k}(1)\widetilde{P}_{k1}(1)$.
- **Counterexamples & structural note** ([ConditionedExtinction.lean](Papers/arxiv_2201_01941/ConditionedExtinction.lean)):
  - `mbpCondExtinctProb_branching_counterexample` refutes Eq. (1.2) on `binaryMBPRates 2 1` at $i = 2, j = 1, t = 1$.
  - `mbpCondExtinctProb_chapman_kolmogorov_counterexample` refutes Eq. (1.1) on `binaryMBPRates 2 1` at $i = j = 1, u = 1, t = 2$.
  - `mbpDualTransitionProb_chapman_kolmogorov` and `mbpDualTransitionProb_branching` verify that the genuine homogeneous Markov branching semigroup associated with extinction conditioning is the $q$-scaled dual transition kernel $\widehat{P}_{ij}(t) = q^{j - i} P_{ij}(t)$, while Theorems 10–11 themselves remain true and are proved directly via $\widetilde{P}_{ij}(t)$'s definition (`theorem10`, `theorem11`).

### 5. Theorem 13, Eq. (4.6) Off-Diagonal $q$-Matrix Formula (`main.tex` lines 1004–1009)

- **Printed statement**: Eq. (4.6) prints the off-diagonal generator entry as
  $$q_{ij} = \frac{j \lambda_{j - i + 1}}{j - i + 1} \quad \text{when } i \ne j.$$
- **Note**: Comparing with the derivation on line 1078, $q_{ij} = \frac{j q^{j-i}}{i}[i a_{j - i + 1} - \delta_{ij} \ln \beta]$, the substitution $\lambda_k = k q^{k - 1} a_k$ applies only when $k = j - i + 1 \ge 2$ (i.e., $j > i$). When $j = i - 1$ ($i \ge 2$), $j - i + 1 = 0$ would make the denominator in Eq. (4.6) zero and $\lambda_0 = 0$, whereas line 1078 yields the strictly positive single-death rate $q_{i, i-1} = (i - 1) q^{-1} a_0 > 0$. When $j + 1 < i$, $q_{ij} = 0$.
- **Counterexample & repair** ([ProcessDefs.lean](Papers/arxiv_2201_01941/ProcessDefs.lean), [MarkovQProcess.lean](Papers/arxiv_2201_01941/MarkovQProcess.lean)):
  - `theorem13_offdiag_formula_counterexample` witnesses `binaryMBPRates 2 1` at $i = 2, j = 1$, proving $q_{21} = \mathcal{Q}'_{21}(0^+) = 2 \ne 0$.
  - `mqpQMatrix` and `theorem13` formalize the four-case generator ($q_{ii}$, $q_{i, i-1} = (i - 1)q^{-1}a_0$ for $i \ge 2$, $q_{ij} = j \lambda_{j-i+1}/(j-i+1)$ for $j > i$, and $0$ otherwise).

### 6. Unnumbered $m(s)$ Display Preceding Eq. (4.9) (`main.tex` lines 1107–1123)

- **Printed statement**: Summing Eq. (4.6) over $j \in \mathcal{E}$ yields $\mathcal{G}_i(s) = \frac{(i - 1)m(s) + g(s)}{s} s^i$ with
  $$m(s) := s \ln \beta + \int_0^s \frac{g(x)}{x}\,dx.$$
- **Note**: Substituting the single-death rate $q_{i, i-1} = (i - 1) q^{-1} a_0$ for $i \ge 2$ contributes an additional term $(i - 1) q^{-1} a_0 s^{i-1}$, so the constant term $a_0 / q$ was omitted from $m(s)$. The true auxiliary generator is
  $$m_{\mathrm{true}}(s) = \frac{a_0}{q} + s \ln \beta + \int_0^s \frac{g(x)}{x}\,dx = \widehat{f}(s).$$
  For $i = 1$ (Eq. (4.10)), the factor $(i - 1)$ vanishes so Eq. (4.10) and Theorem 14 are unaffected.
- **Counterexample & repair** ([QProcessKolmogorov.lean](Papers/arxiv_2201_01941/QProcessKolmogorov.lean)):
  - `mqpAuxGenerator_printed_formula_counterexample` refutes the constant-free expression on `binaryMBPRates 2 1` at $i = 2, s = 1/2$, showing `mqpAuxGenerator a (1/2) = 2 + mPrinted` and contradicting $\mathcal{G}_2(1/2)$ without $+ a_0 / q$.
  - `mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF` and `mqpQMatrixPGF_eq` prove the exact identity with $\widehat{f}(s)$.

### 7. Unnumbered Variance Display Following Eq. (4.15) (`main.tex` lines 1245–1255)

- **Printed statement**: Following Eq. (4.15) for $\mathbb{E}_i W(t)$, Section 4.2 prints
  $$\textsf{Var}_i W(t) = \begin{cases} [\gamma + (i - 1)(1 + \gamma)\beta^t](1 - \beta^t), & \beta < 1, \\ \alpha i t, & \beta = 1. \end{cases}$$
- **Note**: Differentiating $G_i(t; s) = s \widehat{F}(t; s)^{i - 1} \exp(I(t; s))$ twice at $s = 1^-$ requires the second-moment condition $\sum_{j=0}^\infty j^2 \lambda_j < \infty$ (missing from the statement) and adds $I''(t; 1^-)$ from $\exp(I(t; s))$, where $I''(t; 1^-) = \frac{1}{2} I'(t; 1^-)^2 + \sigma_2 \int_0^t \beta^{2\tau}\,d\tau$ with $\sigma_2 = \sum_{j=0}^\infty (j - 1)(j - 2)\lambda_j$. The printed formula omits both the second-moment hypothesis and the strictly positive contribution $I''(t; 1^-)$.
- **Counterexample & repair** ([QProcessMoments.lean](Papers/arxiv_2201_01941/QProcessMoments.lean)):
  - `mqpVariance_formula_counterexample` evaluates `binaryMBPRates 1 1` ($\beta = 1$, $\alpha = 2$, $\sigma_2 = 0$) at $i = 1, t = 1$, proving $\mathrm{Var}_1 W(1) = 4 \ne 2 = \alpha i t$.
  - `tsum_sq_sub_mean_mqpTransitionProb_eq` proves the exact second-moment and variance identity under `Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j)`.

### 8. Eq. (4.16) vs. Eq. (2.12) in the Supercritical Regime (`main.tex` lines 1270–1276)

- **Printed statement**: Section 4.2 states that Eq. (2.12) ($\sum_{j=0}^\infty a_j j \ln j < \infty$) is equivalent to $\sum_{j=1}^\infty a_j q^{j-1} j \ln j < \infty$, and hence necessary and sufficient for Eq. (4.16) ($\sum_{j=1}^\infty \lambda_j \ln j < \infty$).
- **Note**: As noted in Section 2 (lines 434–440), when $q = 1$ (subcritical case) the two series are identical, whereas when $q < 1$ (supercritical case), the factor $q^{j-1}$ decays geometrically so Eq. (4.16) is strictly weaker than Eq. (2.12). The MQP positive-recurrence and stationary theorems (Theorems 15, 16, 18, and 20) depend only on Eq. (4.16).
- **Counterexample & sharp formulation** ([QProcessErgodicity.lean](Papers/arxiv_2201_01941/QProcessErgodicity.lean)):
  - `hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP` proves equivalence for $a < 0$ ($q = 1$).
  - `eq_4_16_supercritical_counterexample` constructs a supercritical rates sequence ($a_0 = 1$, $a_2 = 4$, $a_{n+3} = ((n+3)\ln(n+3))^{-2}$) satisfying `IsRestrictiveMQP a ∧ HasMQPLogCondition a ∧ ¬ HasXLogXCondition a`.

### 9. Theorems 17, 19, and 21: Non-Uniform Remainder Ratio Step and Typography (`main.tex` lines 1388–1389, 1432, 1529, 1574–1575)

- **Printed statements and proof steps**:
  1. Line 1432 (Theorem 19) prints $(\nu t)^{1 + 1/\nu} Q_{i1}(t) \sim \mathcal{N}(t)/a_0$ with equation label `(2.16)` (reusing the tag from Theorem 2 on line 525) and roman $Q_{i1}(t)$ in place of $\mathcal{Q}_{i1}(t)$.
  2. Line 1529 (Theorem 21) prints the norming factor $\mathcal{N}(t)/(\nu n)^{1/\nu}$ instead of $\mathcal{N}(t)/(\nu t)^{1/\nu}$.
  3. Lines 1388–1389 (proof of Theorem 17) assert $R(t; s)/R(t; 0) \to 1$ uniformly for $0 \le s < 1$, and lines 1574–1575 (proof of Theorem 21) assert $R(t; \theta(t))/q(t) \to 1$ for $\theta(t) = \exp(-\theta q(t))$ ($\theta > 0$), where $q(t) = R(t; 0) = \mathcal{N}(t)/(\nu t)^{1/\nu}$.
- **Note**: For $\theta > 0$ and $\theta(t) = \exp(-\theta q(t))$, combining Lemma 2(ii) with Karamata's uniform convergence theorem gives
  $$\frac{R(t; \theta(t))}{q(t)} \longrightarrow \frac{\theta}{(1 + \theta^\nu)^{1/\nu}} \ne 1 \quad \text{as } t \to \infty,$$
  so neither $R(t; \theta(t))/q(t) \to 1$ nor uniform convergence of $R(t; s)/R(t; 0)$ on $[0, 1)$ holds. Nevertheless, the limit $R(t; \theta(t))/(1 - \theta(t)) \to (1 + \theta^\nu)^{-1/\nu}$ together with slow variation at scale $1 / (1 - \theta(t))$ preserves all conclusions of Theorems 17, 19, and 21.
- **Counterexample & proved repair** ([QProcessStationary.lean](Papers/arxiv_2201_01941/QProcessStationary.lean), [ExplosiveScalingLimit.lean](Papers/arxiv_2201_01941/ExplosiveScalingLimit.lean)):
  - `theorem21_proof_remainder_ratio_counterexample` refutes both $R(t; e^{-q(t)})/q(t) \to 1$ (it converges to $2^{-1/\nu}$) and uniform convergence of $R(t; s)/q(t)$ to $1$ on $[0, 1)$ for `powerLawCriticalMBPRates ν` ($\nu \in (0, 1]$).
  - `tendsto_mbpRemainder_div_norming_exp`, `tendsto_mqpPGF_exp_neg_norming`, `theorem17`, `theorem19`, and `theorem21` prove the corrected intermediate limits and the full theorems under standard Lean axioms.

### 10. Theorem 14 Corollary / Eq. (4.13) at $s = 0$ (`main.tex` lines 1207–1215)

- **Printed statement**: Following Theorem 14 (stated on $0 \le s < 1$), the Corollary states that Eq. (4.10), $\frac{\partial G}{\partial t} = h(\widehat{F}) G$ with $G(0; s) = s$, is equivalent to Eq. (4.13),
  $$\int_0^t h\bigl(\widehat{F}(\tau; s)\bigr)\,d\tau = \ln \frac{G(t; s)}{s},$$
  without excluding $s = 0$.
- **Note**: At $s = 0$, the unique solution of Eq. (4.10) with $G(0; 0) = 0$ is $G(t; 0) \equiv 0$, so the quotient $G(t; 0) / 0$ inside the logarithm is $0 / 0$, whereas for $t > 0$ the integral equals $\ln \mathcal{Q}_{11}(t) < 0$ (since $0 < \mathcal{Q}_{11}(t) < 1$ whenever $a_2 + \dots > 0$). Thus Eq. (4.13) requires $s \in (0, 1)$ (with $G_{\mathrm{cand}}(t) > 0$). Similarly, Eqs. (4.9) and (4.12) exhibit a removable $0 / 0$ singularity at $(t, s) = (0, 0)$ where $\widehat{F}(0; 0) = 0$.
- **Counterexample & sharp formulation** ([QProcessKolmogorov.lean](Papers/arxiv_2201_01941/QProcessKolmogorov.lean)):
  - `corollary_mqpSinglePGF_ode_iff_zero_counterexample` witnesses `binaryMBPRates 2 1` at $s = 0, t = 1$, proving `mqpSinglePGF a · 0` solves Eq. (4.10) while the integral equals $\ln \mathcal{Q}_{11}(1) < 0 \ne 0 = \ln(0 / 0)$.
  - `corollary_mqpSinglePGF_ode_iff` proves the sharp equivalence on $s \in (0, 1)$, and `mqpPGF_eq_exp_integral` proves the cross-multiplied exponential formula Eq. (4.14) on all of $[0, 1)$.

### 11. Theorem 20 Generalized Schröder Quotient at $s = 0$ and Notation (`main.tex` lines 1461, 1475, 1482, 1515–1519)

- **Printed statement**: Theorem 20 states the generalized Schröder functional equation in quotient form,
  $$\mathcal{W}\bigl(\widehat{F}(t; s)\bigr) = \frac{\widehat{F}(t; s)}{G(t; s)}\,\mathcal{W}(s) \quad \text{for } 0 \le s < 1.$$
  (In `main.tex` lines 1461, 1475, and 1482, $\mathcal{U}$ is also misprinted in place of $\mathcal{W}$.)
- **Note**: At $s = 0$ and any $t > 0$, we have $\widehat{F}(t; 0) = P_{10}(t) / q > 0$ and $\mathcal{W}(\widehat{F}(t; 0)) > 0$ (since $\omega_1 = 1 > 0$), whereas $G(t; 0) = 0$ and $\mathcal{W}(0) = 0$, producing $0 / 0$ on the right-hand side. Clearing the denominator $G(t; s)$ extends the identity to all of $s \in [0, 1)$.
- **Counterexample & repair** ([QProcessRatioLimits.lean](Papers/arxiv_2201_01941/QProcessRatioLimits.lean)):
  - `theorem20_schroeder_zero_counterexample` witnesses `binaryMBPRates 2 1` at $t = 1, s = 0$, proving $G(1; 0) = 0$, $\mathcal{W}(0) = 0$, and $\mathcal{W}(\widehat{F}(1; 0)) > 0$.
  - `theorem20` proves both the cross-multiplied Schröder identity $G(t; s)\,\mathcal{W}(\widehat{F}(t; s)) = \widehat{F}(t; s)\,\mathcal{W}(s)$ on $0, 1)$ and the quotient identity on $(0, 1)$.

## Source & Attribution

- **Title**: *On conditioned limit structure of the Markov branching process without finite second moment*
- **Author(s)**: Azam Imomov
- **Copyright**: Copyright © 2021 Imomov A.A
- **Source**: https://arxiv.org/abs/2201.01941 (`arXiv:2201.01941v1`, canonical identifier `arXiv:2201.01941`); Malaysian Journal of Mathematical Sciences (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder formalizes Azam A. Imomov's paper `arXiv:2201.01941v1` ([`main.tex`, 1,721 lines, 0 figures). Every compiled definition, regularity predicate, equation `(1.1)`–`(1.7)`, `(2.1)`–`(2.19)`, `(3.1)`–`(3.14)`, `(4.1)`–`(4.31)`, Lemmas 1–3, and Theorems 1–21 is formalized inside `namespace Papers.arxiv_2201_01941` and checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external conjecture assumptions.

Where compiled source statements contain sign discrepancies, missing boundary exclusions, omitted terms, or false semigroup claims under standing assumptions, those discrepancies are verified by compiling counterexamples on explicit branching processes and accompanied by proved repairs; see `## Formalization Notes`.

## Foundational Carriers

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Probability.BranchingProcess.ContinuousTime.Defs`: `ProbabilityTheory.IsMarkovBranchingRates`, `ProbabilityTheory.HasFiniteBranchingMean`, `ProbabilityTheory.branchingMean`, `ProbabilityTheory.IsSubcriticalMBP`, `ProbabilityTheory.IsCriticalMBP`, `ProbabilityTheory.IsSupercriticalMBP`, `ProbabilityTheory.mbpInfinitesimalPGF`, `ProbabilityTheory.mbpExtinctionProb`, `ProbabilityTheory.mbpDecayBase`, `ProbabilityTheory.mbpScaledInfinitesimalPGF`, `ProbabilityTheory.binaryMBPRates`, and `ProbabilityTheory.powerLawCriticalMBPRates`.
- `PaperLib.Probability.BranchingProcess.ContinuousTime.Semigroup`: `ProbabilityTheory.mbpSingleMeasure`, `ProbabilityTheory.mbpTransitionMeasure`, `ProbabilityTheory.mbpTransitionProb`, `ProbabilityTheory.mbpPGF`, `ProbabilityTheory.mbpScaledPGF`, backward Kolmogorov ODE, branching power laws, and Chapman–Kolmogorov identities.
- `PaperLib.Analysis.Asymptotics.{RegularVariation,Karamata,KaramataInverse,Tauberian.HardyLittlewood}`: Karamata regular/slow variation, Seneta–Karamata asymptotic inverses, and the Hardy–Littlewood Tauberian theorem for power series.
- `PaperLib.Probability.Distributions.CountConvergence`: Vitali/generating-function convergence for discrete laws on $\mathbb{N}$.
- `TauCeti.Analysis.CompletelyMonotone.{Bernstein.Power,Laplace.Representation}` and `TauCeti.Probability.{GeneratingFunction,Cdf,Distributions.Gamma.Basic,Distributions.Gamma.Cdf}`: Hausdorff–Bernstein–Widder Laplace representability, CDF convergence, and gamma/Erlang specializations.

## Module Map

- [Papers/arxiv-2201.01941.lean](Papers/arxiv_2201_01941/): root export module importing all 18 submodules below.
- [Defs.lean](Papers/arxiv_2201_01941/Defs.lean): regularity conditions (`HasCriticalRegularVariation` Eq. `(1.7)`, `HasXLogXCondition` Eq. `(2.12)`), asymptotic norming (`IsCriticalNormingSeq` Eq. `(2.3)`, `mbpCriticalNorming`), remainder `mbpRemainder`, survival probability `mbpSurvivalProb`, auxiliary transforms (`mbpAsymptoticFactorTime`, `mbpAsymptoticFactor`, `mbpIntegralTransform`, `mbpInvSlowlyVarying`), strict positivity `mbpTransitionProb_pos`, flow invariance, and separation-of-variables Eq. `(2.5)`.
- [ProcessDefs.lean](Papers/arxiv_2201_01941/ProcessDefs.lean): shared Section 2.2, Section 3, and Section 4 carriers (`mbpRatioLimit`, `mbpRatioPGF`, `IsLambdaInvariantMeasure`, `mbpCondExtinctProb`, `mbpYaglomProb`, `mqpTransitionProb`, `mqpIntensity`, `mqpQMatrix`, `IsRestrictiveMQP`, `IsExplosiveMQP`, `HasMQPLogCondition`, `mqpStationaryDist`, `mqpExplosiveLimitCoeff`, `mqpRatioLimit`, `mqpExplosiveLimitMeasure`, `mqpExplosiveLimitCDF`) and long-time PGF convergence.
- [AuxiliaryAsymptotics.lean](Papers/arxiv_2201_01941/AuxiliaryAsymptotics.lean): finite-variance specialization of Eq. `(1.7)`, Lemma 1(i)–(ii) (Eqs. `(2.1)`–`(2.9)`), Sevastyanov–Yang $x \log x$ / Eq. `(4.16)` integrability, $\mathcal{A}(t; s) \to \mathcal{A}(s)$, Eq. `(2.11)` integral identity + sign counterexample (`eq_2_11_sign_counterexample`), and $\mathcal{A}(s)/(q - s) \to 1$.
- [LocalReturnLimits.lean](Papers/arxiv_2201_01941/LocalReturnLimits.lean): MBP first moment $\mathbb{E}_i Z(t) = i e^{at}$, Lemma 2(i)–(ii) (Eqs. `(2.13)`–`(2.15)`) + supercritical boundary counterexample at $s = q$ (`lemma2_noncritical_counterexample_at_extinctionProb`), Theorems 1–2 (Eq. `(2.16)`), and Eq. `(3.7)`.
- [MonotoneRatio.lean](Papers/arxiv_2201_01941/MonotoneRatio.lean): Lemma 3 (Eq. `(2.17)`), generating-function convergence $\mathbf{M}_i(t; s) \to i q^{i-1} \mathbf{M}(s)$ on $[0, 1)$, integral/derivative representation of $\mathbf{M}(s)$ on $[0, q)$, and Eqs. `(2.18)`–`(2.19)`.
- [LambdaInvariance.lean](Papers/arxiv_2201_01941/LambdaInvariance.lean): Theorem 5 (Eqs. `(3.2)`–`(3.3)`, uniqueness up to scalar multiple `theorem5_uniqueness_upto_const` + counterexample `theorem5_strict_uniqueness_counterexample`), uniqueness of `IsLambdaInvariantMeasure`, and critical stationary identity.
- [InvariantMeasures.lean](Papers/arxiv_2201_01941/InvariantMeasures.lean): Theorems 3–4 (multi-ancestor local return limits), Theorems 6–7 (explicit $\mathbf{M}(s)$ in Eqs. `(3.4)`–`(3.6)`), $\sum \mu_j$ convergence/divergence dichotomy, Karamata–Tauberian Theorem 8 (Eq. `(3.8)`), and Theorem 9 (decay parameter $\lambda_{\mathcal{S}}$).
- [ConditionedExtinction.lean](Papers/arxiv_2201_01941/ConditionedExtinction.lean): conditioned finite-extinction laws $\widetilde{P}_{ij}(t)$ (Eqs. `(3.9)`–`(3.10)`), branching and Chapman–Kolmogorov counterexamples (`mbpCondExtinctProb_branching_counterexample`, `mbpCondExtinctProb_chapman_kolmogorov_counterexample`), and the true $q$-scaled dual branching semigroup `mbpDualTransitionProb`.
- [YaglomLimit.lean](Papers/arxiv_2201_01941/YaglomLimit.lean): Theorem 10 (non-critical Yaglom limit $\widetilde{P}_{ij}(t) \to \nu_j$, generating-function identity Eq. `(3.11)`, and Sevastyanov $a < 0$ special case).
- [CriticalConditionedExtinction.lean](Papers/arxiv_2201_01941/CriticalConditionedExtinction.lean): Section 3 Remark ($\sum j \widetilde{P}_{ij}(t) \to q / \mathcal{A}(0)$ and $\mathcal{V}$-invariance) and Theorem 11 (Eqs. `(3.12)`–`(3.14)`, critical conditioned limit $\nu t \, \mathcal{V}_i(t; s) \to \mathcal{M}(s)$ and Hardy–Littlewood–Karamata tail Eq. `(3.14)`).
- [MarkovQProcess.lean](Papers/arxiv_2201_01941/MarkovQProcess.lean): Section 4.1 MQP limit construction (Eq. `(4.1)`), intensities $\lambda_j$ (Eqs. `(4.2)`–`(4.3)`), Theorem 12 (Eq. `(4.5)` stochastic Feller transition function), and Theorem 13 (Eqs. `(4.6)`–`(4.8)` $q$-matrix, backward Kolmogorov system, and single-death counterexample `theorem13_offdiag_formula_counterexample`).
- [QProcessKolmogorov.lean](Papers/arxiv_2201_01941/QProcessKolmogorov.lean): repaired auxiliary generator `mqpAuxGenerator` + printed-formula counterexample `mqpAuxGenerator_printed_formula_counterexample`, forward/backward generating-function ODEs (Eqs. `(4.9)`–`(4.14)`), Corollary + $s = 0$ counterexample (`corollary_mqpSinglePGF_ode_iff_zero_counterexample`), and Theorem 14 (uniform differentiability and minimal uniqueness).
- [QProcessMoments.lean](Papers/arxiv_2201_01941/QProcessMoments.lean): Section 4.2 MQP mean $\mathbb{E}_i W(t)$ (Eq. `(4.15)`), asymptotic mean behavior, repaired exact variance formula `tsum_sq_sub_mean_mqpTransitionProb_eq`, and variance counterexample `mqpVariance_formula_counterexample`.
- [QProcessErgodicity.lean](Papers/arxiv_2201_01941/QProcessErgodicity.lean): Eq. `(4.16)` vs. Eq. `(2.12)` subcritical equivalence (`hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP`) and supercritical separation counterexample (`eq_4_16_supercritical_counterexample`), and Theorem 15 (`theorem15_positive`, `theorem15_null`).
- [QProcessStationary.lean](Papers/arxiv_2201_01941/QProcessStationary.lean): Theorems 16 & 18 (restrictive stationary distribution $\{u_j\}$, Schröder equation Eq. `(4.17)`, and local limit) and Theorems 17 & 19 (explosive scaling limits Eqs. `(4.18)`–`(4.23)` and local limit for $\mathcal{Q}_{i1}(t)$).
- [QProcessRatioLimits.lean](Papers/arxiv_2201_01941/QProcessRatioLimits.lean): Theorem 20 (general MQP ratio limits Eqs. `(4.24)`–`(4.27)`, invariant measure $\{\omega_j\}$, generalized Schröder equation on $[0, 1)$, and $s = 0$ quotient counterexample `theorem20_schroeder_zero_counterexample`).
- [ExplosiveLimitLaw.lean](Papers/arxiv_2201_01941/ExplosiveLimitLaw.lean): Hausdorff–Bernstein–Widder representation of `mqpExplosiveLimitMeasure` / `mqpExplosiveLimitCDF`, absence of atoms, Laplace continuity theorem on $\mathbb{R}_{\ge 0}$, $\nu = 1$ Erlang specialization, and `hasCriticalRegularVariation_powerLawCriticalMBPRates`.
- [ExplosiveScalingLimit.lean](Papers/arxiv_2201_01941/ExplosiveScalingLimit.lean): moving-argument remainder/PGF limits, Theorem 21 (Eqs. `(4.28)`–`(4.31)`), non-uniform remainder counterexample (`theorem21_proof_remainder_ratio_counterexample`), and joint domain benchmarks (`powerLawCriticalMBPRates_joint_benchmark`, `subcritical_supercritical_joint_benchmark`).

## Result Index

| Source Result | Lean Declaration(s) | Module |
| --- | --- | --- |
| Eq. `(1.7)` & finite-variance case | `HasCriticalRegularVariation`, `hasCriticalRegularVariation_of_summable_second_moment` | `Defs`, `AuxiliaryAsymptotics` |
| $\mathbb{E}_i Z(t) = i e^{at}$ | `tsum_mul_mbpTransitionProb_eq` | `LocalReturnLimits` |
| Eqs. `(2.1)`–`(2.9)`, Lemma 1(i)–(ii) | `lemma1_noncritical`, `isCriticalNormingSeq_mbpCriticalNorming`, `lemma1_critical` | `AuxiliaryAsymptotics` |
| Eqs. `(2.10)`–`(2.12)` | `tendsto_mbpAsymptoticFactorTime`, `integral_mbpAsymptoticFactor_zero_eq_log`, `eq_2_11_sign_counterexample` | `AuxiliaryAsymptotics` |
| Lemma 2(i)–(ii) (Eqs. `(2.13)`–`(2.15)`) | `lemma2_noncritical`, `lemma2_noncritical_counterexample_at_extinctionProb`, `lemma2_critical` | `LocalReturnLimits` |
| Theorems 1 & 2 (Eq. `(2.16)`) | `theorem1`, `theorem2` | `LocalReturnLimits` |
| Lemma 3 & Eqs. `(2.17)`–`(2.19)` | `lemma3`, `mbpRatioPGF_eq_integral`, `hasDerivAt_mbpRatioPGF`, `tendsto_mbpTransitionProb_div_one_one` | `MonotoneRatio` |
| Theorems 3 & 4 | `theorem3`, `theorem4` | `InvariantMeasures` |
| Theorem 5 (Eqs. `(3.1)`–`(3.3)`) | `theorem5_functional_eq`, `theorem5_invariant_eq`, `theorem5_uniqueness_upto_const`, `theorem5_strict_uniqueness_counterexample` | `LambdaInvariance` |
| Theorems 6–9 & Eqs. `(3.4)`–`(3.8)` | `theorem6`, `theorem7`, `theorem8`, `theorem9`, `tendsto_critical_remainder_ratio_sub` | `InvariantMeasures`, `LocalReturnLimits` |
| Eqs. `(3.9)`–`(3.10)` & dual semigroup | `hasSum_mbpCondExtinctProb`, `mbpCondExtinctProb_branching_counterexample`, `mbpCondExtinctProb_chapman_kolmogorov_counterexample`, `mbpDualTransitionProb_chapman_kolmogorov`, `mbpDualTransitionProb_branching` | `ConditionedExtinction` |
| Theorem 10, Remark, Eq. `(3.11)` | `theorem10`, `tendsto_tsum_mul_mbpCondExtinctProb`, `mbpYaglomPGF_invariance_eq` | `YaglomLimit`, `CriticalConditionedExtinction` |
| Theorem 11 (Eqs. `(3.12)`–`(3.14)`) | `isEquivalent_mbpCondExtinctPGF_critical`, `hasSum_mbpIntegralTransformCoeff`, `theorem11` | `CriticalConditionedExtinction` |
| Eqs. `(4.1)`–`(4.8)`, Theorems 12 & 13 | `theorem12`, `theorem13`, `theorem13_offdiag_formula_counterexample` | `MarkovQProcess` |
| Eqs. `(4.9)`–`(4.14)`, Corollary, Theorem 14 | `mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF`, `mqpAuxGenerator_printed_formula_counterexample`, `corollary_mqpSinglePGF_ode_iff`, `corollary_mqpSinglePGF_ode_iff_zero_counterexample`, `theorem14` | `QProcessKolmogorov` |
| Eq. `(4.15)` & variance structure | `tsum_mul_mqpTransitionProb_eq`, `tendsto_tsum_mul_mqpTransitionProb_atTop`, `tsum_sq_sub_mean_mqpTransitionProb_eq`, `mqpVariance_formula_counterexample` | `QProcessMoments` |
| Eq. `(4.16)` & Theorem 15 | `hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP`, `eq_4_16_supercritical_counterexample`, `theorem15_positive`, `theorem15_null` | `QProcessErgodicity` |
| Theorems 16–19 & Eqs. `(4.17)`–`(4.23)` | `theorem16`, `theorem17`, `theorem18`, `theorem19` | `QProcessStationary` |
| Theorem 20 (Eqs. `(4.24)`–`(4.27)`) | `mqpPGF_div_one_one_eq_exp_integral`, `theorem20`, `theorem20_schroeder_zero_counterexample` | `QProcessRatioLimits` |
| Theorem 21 (Eqs. `(4.28)`–`(4.31)`) | `theorem21`, `mqpExplosiveLimitCDF_one_eq_erlang`, `theorem21_proof_remainder_ratio_counterexample` | `ExplosiveLimitLaw`, `ExplosiveScalingLimit` |
| Joint intended-domain benchmarks | `powerLawCriticalMBPRates_joint_benchmark`, `subcritical_supercritical_joint_benchmark` | `ExplosiveScalingLimit` |
