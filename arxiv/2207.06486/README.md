# Distributions of Hook Lengths Divisible by Two or Three (`arXiv:2207.06486v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hannah Lang, Hamilton Wan, and Nancy Xu, *Distributions of Hook Lengths
Divisible by Two or Three*, `arXiv:2207.06486v2` (`hooklengthdistributionsv2.tex`),
published in *Journal of Number Theory* (2023), DOI `10.1016/j.jnt.2022.11.016`.

## Formalization Notes

Reference source: `hooklengthdistributionsv2.tex` (`arXiv:2207.06486v2`, Hannah Lang, Hamilton Wan, Nancy Xu, *Distributions of Hook Lengths Divisible by Two or Three*).

All counterexamples below compile under standard Lean axioms in `Papers/arxiv_2207_06486/Errata.lean`.

### 1. Ordered $t$-Tuples vs. Unordered Multisets in the Definition of $t$-Colored Partitions
- **Location**: Section 2, Definition 2.1 (lines 420–425).
- **Note**: The prose defines a $t$-colored partition of $n$ as a *multiset* of $t$ nonincreasing sequences of positive integers summing to $n$, whereas Equation (7) ($\prod_{m \ge 1} (1 - y^m)^{-t}$) and all subsequent counts $a(m)$ and $b(m)$ count *ordered* $t$-tuples of partitions (equivalently, partitions where parts carry one of $t$ distinguishable colors).
- **Counterexample (`erratum_coloredPartition_multiset_counterexample`)**: At $t = 2$ and $n = 1$, there is only $1$ unordered $2$-element multiset of integer partitions summing to $1$, whereas `Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 1) = 2` (matching the coefficient of $y^1$ in $\prod_{m \ge 1} (1 - y^m)^{-2}$).
- **Formalized resolution**: `Defs.lean` (`card_coloredPartition_eq_tuple`, `tsum_coloredPartition_gf`) uses ordered $t$-tuples of partitions throughout.

### 2. Right-Endpoint Singularity ($m = 0$) in Theorem 1.3(a) and Index Typo in Lemma 2.5
- **Location**: Theorem 1.3(a) (lines 318–320) and the proof of Lemma 2.5 (line 481).
- **Note**: Theorem 1.3(a) states $f_{2; n}(x) \sim h_{2; n}(x)(1 + \beta_2(x, n))$ for all $x$ with $f_{2; n}(x) \ne 0$. When $n$ is a triangular number, the right endpoint $x = \frac{n \pi}{\sqrt{3 n}}$ corresponds to $m = 0$ hooks divisible by $2$, so $f_{2; n}(x) > 0$, while the denominator of $h_{2; n}(x)$ contains $(\frac{n}{2} - \frac{\sqrt{3n}}{2\pi} x)^{5/4} = 0^{5/4} = 0$. Separately, the proof of Lemma 2.5 writes $n$ in place of $m$ inside the Meinardus asymptotic for $a(m)$.
- **Counterexample (`erratum_t2_endpoint_counterexample`)**: At $n = 3$ and $x = \pi \in \mathcal{S}_{2; 3}$ (so $m = 0$), `0 < scaledHookDivPMF 2 3 Real.pi` while `h2Approx 3 Real.pi = 0`, so `scaledHookDivPMF 2 3 Real.pi ≠ h2Approx 3 Real.pi * (1 + β)` for every `β : ℝ`.
- **Formalized resolution**: `intro_thm_pmf_no_converge_a` imposes the interior condition `1 ≤ scaledSupportIndex 2 n x`, and `intro_thm_pmf_no_converge_a_bounded` covers bounded $|x| \le B$ with $n \ge N_0(B, \varepsilon)$ (where $1 \le m$ holds automatically). `lem_meinardus` uses the exact $m$-dependent Meinardus main term.

### 3. Right-Endpoint Singularity ($m = 0$) and Negative-$x$ Limit in Theorem 1.4
- **Location**: Theorem 1.4(a, b) (lines 346–351) and Lemma 2.11 (line 566).
- **Note**:
  - In part (a), at $m = 0$ (which lies in the support whenever $c(n) \ne 0$), $f_{3; n}(x) > 0$ whereas the denominator of $h_{3; n}(x)$ contains $(n - \frac{\sqrt{6n}}{\pi} x)^{3/2} = 0^{3/2} = 0$.
  - In part (b), the paper states $h_{3; n}(x) \to \frac{3\sqrt{3}}{2\pi} g_3(x)$ for *all* $x \in \mathbb{R}$. Because the Gamma density $g_3(x)$ vanishes for $x < 0$ whereas $h_{3; n}(x) \to \frac{3\sqrt{3}}{2\pi} e^{-x} > 0$, this equality holds only for $x \ge 0$.
  - In Lemma 2.11 (line 566), $f_{3; n}(m) \ne 0$ denotes $p_3(m, n) \ne 0$. (In Figure 8's caption on line 369, $f_{2; 10000}$ is a typographical slip for $f_{3; 10000}$.)
- **Counterexamples (`erratum_t3_endpoint_counterexample`, `erratum_t3_neg_limit_counterexample`)**:
  - At $n = 1$ and $x = \pi / \sqrt{6} \in \mathcal{S}_{3; 1}$ ($m = 0$), `0 < scaledHookDivPMF 3 1 (Real.pi / Real.sqrt 6)` while `h3Approx 1 (Real.pi / Real.sqrt 6) = 0`.
  - At $x = -1$, `h3Approx n (-1)` converges to `3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp 1 > 0`, whereas `limitingGammaPDF 3 (-1) = 0`.
- **Formalized resolution**: `intro_thm_pmf_converge_t3_a` includes `1 ≤ scaledSupportIndex 3 n x` (with bounded-$x$ version `intro_thm_pmf_converge_t3_a_bounded`); `intro_thm_pmf_converge_t3_b_exp` proves convergence to $\frac{3\sqrt{3}}{2\pi} e^{-x}$ for all $x \in \mathbb{R}$, and `intro_thm_pmf_converge_t3_b` proves convergence to $\frac{3\sqrt{3}}{2\pi} g_3(x)$ for $x \ge 0$.

### 4. Argument Shift $k \mapsto 3k + 1$ in the Remark on $c(k)$
- **Location**: Section 2.2, Remark following Lemma 2.11 (line 574).
- **Note**: The remark states that $c(k) = \sum_{d \mid 3k + 1} \left(\frac{d}{3}\right)$ is odd if and only if $k$ is a perfect square, and writes $k = r_1^2 r_2$ when identifying $c(k)$ with the number of divisors of $r_2$. Both statements apply to $3k + 1$ rather than $k$.
- **Counterexamples (`erratum_charSum_odd_counterexample`, `erratum_charSum_factorization_counterexample`)**:
  - At $k = 5$, $3 \cdot 5 + 1 = 4^2$ gives $c(5) = 1$ (odd) even though $5$ is not a square; at $k = 4$, $3 \cdot 4 + 1 = 13$ gives $c(4) = 2$ (even) even though $4 = 2^2$ is a square.
  - Factoring $k = 4 = 2^2 \cdot 1$ gives $r_1 = 2$ and $r_2 = 1$ with $1$ having $1$ divisor, whereas $c(4) = 2$.
- **Formalized resolution**: `odd_threeCoreCharSum_iff` proves `Odd (threeCoreCharSum k) ↔ IsSquare (3 * k + 1)`, and `exists_mod_three_split_and_threeCoreCharSum_eq_card_divisors` establishes the factorization $3k + 1 = r_1^2 r_2$ with $c(k) = |\{d : d \mid r_2\}|$.

### 5. Mode Formula at $t = 2$ in Theorem 1.5(a)
- **Location**: Theorem 1.5(a) (line 385).
- **Note**: Theorem 1.5(a) gives $\mathrm{mo}_t(n) \sim \frac{n}{t} - \frac{(t - 3)\sqrt{6n}}{2\pi t}$ for all $t \ge 2$. At $t = 2$, this formula evaluates to $\frac{n}{2} + \frac{\sqrt{6n}}{4\pi} > \frac{n}{2}$, which exceeds the deterministic upper bound $\hat{Y}_2(n) \le \lfloor n / 2 \rfloor$ for every partition of $n$. (The Gamma shape parameter $k(2) = 1/2 < 1$ makes $g_2(x)$ diverge as $x \to 0^+$, so the Gamma distribution's mode lies at the boundary $0$ rather than $(k - 1)\theta$.)
- **Counterexample (`erratum_t2_mode_exceeds_bound`)**: For every $n \ge 1$ and every `π : n.Partition`, `(π.hookDivCount 2 : ℝ) ≤ (n / 2 : ℕ) ≤ n / 2 < approxModeFormula 2 n`.
- **Formalized resolution**: `limitingGamma_mode_and_shifted_mode` establishes the shifted Gamma density mode formula for all $t \ge 3$ (the discrete support of $\hat{Y}_3(n)$ itself has asymptotic density $0$ of nonzero weights, so the mode statement refers to the limiting Gamma density).

### 6. Sign Flip in the Theorem 1.5(b) CDF Limit and Omitted $i$ in the Section 3 Characteristic Function
- **Location**: Theorem 1.5(b) (line 386) and Section 3, proof of Theorem 1.5 (line 639).
- **Note**:
  - Because $\hat{Y}_t(n) = \frac{n}{t} - \sigma_t(n)\widetilde{Y}_t(n)$ carries a negative sign before $\widetilde{Y}_t(n)$, the event $\{\hat{Y}_t(n) \le \mu_t(n) + \sigma_t(n) x\}$ corresponds to $\{\widetilde{Y}_t(n) \ge r(t) - x\}$, whose probability converges to $1 - F_{k(t), \theta(t)}(r(t) - x) = 1 - \frac{\gamma((t - 1)/2, (t - 1)/2 - \sqrt{(t - 1)/2}\, x)}{\Gamma((t - 1)/2)}$, rather than the printed expression $\frac{\gamma((t - 1)/2, \sqrt{(t - 1)/2}\, x + (t - 1)/2)}{\Gamma((t - 1)/2)}$ (which decreases to $0$ as $x \to -\infty$ and approaches $1$ only as $x \to +\infty$, missing the finite right support bound).
  - On line 639, the characteristic function of $a X_{k, \theta} + b$ is printed as $e^{br} / (1 - i \theta a r)^k$, omitting $i$ in $e^{br}$ (line 645 restores $e^{ibr}$).
- **Counterexamples (`erratum_cdf_limit_t3_x1_counterexample`, `erratum_cdf_limit_t3_x0_counterexample`, `erratum_shifted_charFun_missing_I_counterexample`)**:
  - At $t = 3, x = 1$, the true limit of $F_3(\xi_{3,n}(1), n)$ is $1$, whereas `paperCDFClaim 3 1 = 1 - Real.exp (-2) < 1`.
  - At $t = 3, x = 0$, the true limit of $F_3(\xi_{3,n}(0), n)$ is `Real.exp (-1) < 1 / 2`, whereas `paperCDFClaim 3 0 = 1 - Real.exp (-1) > 1 / 2`.
  - At $t = 3, r = 1, a = -1, b = 1$, $|e^{1} / (1 + i)| = e / \sqrt{2} > 1$, so the printed expression cannot be the characteristic function of any probability measure on $\mathbb{R}$.
- **Formalized resolution**: `intro_thm_convergence_in_distribution_b` proves convergence to the true complementary regularized Gamma limit for all $t \ge 2$, and `tendsto_charFun_centeredHookDivRV` uses `Complex.exp (Complex.I * gammaRate t * r)`.

## Source & Attribution

- **Title**: *Distributions of hook lengths divisible by two or three*
- **Author(s)**: Hannah Lang, Hamilton Wan, Nancy Xu
- **Copyright**: Copyright © 2023 Hannah Lang, Hamilton Wan, Nancy Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06486 (`arXiv:2207.06486v2`); DOI: https://doi.org/10.1016/j.jnt.2022.11.016; Journal of Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Proposition 3.1 and Theorem 1.5 are proved for all integers $t \ge 2$ (extending the paper's $t \in \{2, 3\}$ statement in Proposition 3.1).
- **Open conjecture**: Section 4's local-limit conjecture (Conjecture 4.1) for $t \ge 4$ is defined (not assumed or axiomatized) as `Nat.Partition.HookLengthLocalLimitConjecture` in `PaperLib/Combinatorics/Young/HookDivisibility.lean` and shown equivalent to convergence of `scaledHookDivPMF` in `hookLengthLocalLimitConjecture_iff_scaledHookDivPMF`.
- **Statement clarifications and repairs**: Several boundary and sign issues in the preprint statements (detailed in `## Formalization Notes` with machine-checked counterexamples in `Papers/arxiv_2207_06486/Errata.lean`) are documented and repaired in the formalized theorems: ordered $t$-tuples vs. unordered multisets in the $t$-colored partition definition; the right-endpoint singularity $m = 0$ in Theorems 1.3(a) and 1.4(a); the $x < 0$ support restriction in Theorem 1.4(b); the $3k + 1$ argument in the $3$-core parity/divisor remark; the $t = 2$ mode formula in Theorem 1.5(a) (which exceeds $n / 2$, whereas `limitingGamma_mode_and_shifted_mode` proves the shifted limiting Gamma mode for $t \ge 3$); and the sign flip in the Theorem 1.5(b) CDF limit (plus the omitted $i$ in the Section 3 shifted characteristic-function display).
- **Unformalized non-theorem content**: Numerical plots and empirical tables (Figures 1–11 in `hooklengthdistributionsv2.tex`, except the illustrative Young diagram of $\lambda = (6, 4, 3, 1)$ in Example 1, which is verified in `Defs.lean`) are omitted as non-theorem computational visualizations.

## Module Map

### Supporting `PaperLib` Modules

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/NumberTheory/Sieve/ModThreeValuation.lean` | $O(N / \sqrt{\log N})$ Selberg sieve upper bound for integers with even $r$-adic valuation at primes $r \equiv 2 \pmod{3}$ |
| `PaperLib/Combinatorics/Young/HookDivisibility.lean` | $t$-divisible hook cells and counts, James–Kerber abacus quotient identity, Han generating function, Gauss $2$-core & Han–Ono $3$-core formulas, `HookLengthLocalLimitConjecture` |
| `PaperLib/Combinatorics/Partition/ColoredAsymptotic.lean` | Quantitative $O(m^{-1/2})$ saddle-point asymptotics for $t$-colored partitions (Meinardus / Hardy–Ramanujan) |

### Paper Modules (`namespace Papers.arxiv_2207_06486`)

| File | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_06486.lean` | Umbrella export | Re-exports all paper modules |
| `Defs.lean` | Section 1, Fig. 1 Example, Eqs. (2)–(7), Definition 2.1, Conjecture 4.1 | `examplePartition14`, `twoColoredCount`, `threeColoredCount`, `threeCoreCharSum`, `hookDivGenFun`, `hookDivRV`, `normalizedHookDivRV`, `hookDivCDF`, `limitingGammaMeasure`, `limitingGammaPDF`, `scaledSupportDomain`, `scaledHookDivPMF`, `hookDivMean`, `hookDivVar`, `approxMean`, `approxModeFormula`, `approxStd`, `approxVar`, `hookLengthLocalLimitConjecture_iff_scaledHookDivPMF` |
| `EvenHooks.lean` | Sec. 2.1 (Prop. 2.2, Cors. 2.3–2.4, Lem. 2.5), Sec. 1 Remark ($t=2$), Theorems 1.1 & 1.3 | `prop_explicit_coefficients_t_2`, `cor_deg_p_2`, `cor_vanishing_coefficients_t_2`, `cor_vanishing_coefficients_t_2_zero_density`, `intro_thm_support_t2_a`, `intro_thm_support_t2_b`, `intro_thm_support_t2_c`, `lem_meinardus`, `h2Approx`, `intro_thm_pmf_no_converge_a`, `intro_thm_pmf_no_converge_a_bounded`, `intro_thm_pmf_no_converge_b`, `intro_thm_pmf_no_converge_b_not_tendsto` |
| `ThreeHooks.lean` | Sec. 2.2 (Prop. 2.6, Cors. 2.7–2.10), Sec. 1 Remark ($t=3$), Theorem 1.2 | `prop_explicit_coefficients_t_3`, `cor_zero_coeffs_t_3`, `cor_deg_P_3`, `cor_prime_three_hooks`, `cor_vanishing_coefficients_t_3`, `cor_vanishing_coefficients_t_3_zero_density`, `intro_thm_support_t3_a`, `intro_thm_support_t3_b`, `intro_thm_support_t3_c` |
| `ThreeHooksPMF.lean` | Lemma 2.11, Remarks (Sections 1 & 2.2), Theorem 1.4 | `lem_meinardus_t3`, `odd_threeCoreCharSum_iff`, `tendsto_even_threeCoreCharSum_density`, `exists_mod_three_split_and_threeCoreCharSum_eq_card_divisors`, `h3Approx`, `threeCoreScalar`, `intro_thm_pmf_converge_t3_a`, `intro_thm_pmf_converge_t3_a_bounded`, `intro_thm_pmf_converge_t3_b_exp`, `intro_thm_pmf_converge_t3_b` |
| `SaddlePointMajor.lean` | Sec. 3 major-arc contour & Gaussian estimate | `hookDivPolyAsymptoticMain`, `eval_hookDivPoly_eq_shifted_integral`, `major_arc_integral_sub_main_bound` |
| `SaddlePoint.lean` | Proposition 3.1 for all $t \ge 2$ | `prop_formula_hookDivPoly`, `prop_formula_hookDivPoly_mul_one_add`, `tendsto_eval_hookDivPoly_div_card_partition` |
| `DistributionLimit.lean` | Sec. 3 Lévy theorem, Theorem 1.5(a) weak limit & mode, amended Theorem 1.5(b) | `levy_continuity_theorem`, `levy_continuity_theorem_exists`, `tendsto_charFun_normalizedHookDivRV`, `tendstoInDistribution_normalizedHookDivRV`, `tendstoInDistribution_centeredHookDivRV`, `limitingGamma_shifted_mean_and_var`, `limitingGamma_mode_and_shifted_mode`, `intro_thm_convergence_in_distribution_b`, `intro_thm_convergence_in_distribution_b_two`, `intro_thm_convergence_in_distribution_b_three` |
| `Moments.lean` | Theorem 1.5(a) discrete mean and variance asymptotics | `exists_eventually_integral_exp_normalizedHookDivRV_le`, `tendsto_integral_normalizedHookDivRV`, `tendsto_variance_normalizedHookDivRV`, `tendsto_hookDivMean_sub_approxMean_div_sqrt`, `hookDivMean_isEquivalent_approxMean`, `hookDivVar_isEquivalent_approxVar`, `intro_thm_convergence_in_distribution_a` |
| `Errata.lean` | Formalization notes refutations & joint non-vacuity witness | `erratum_coloredPartition_multiset_counterexample`, `erratum_t2_endpoint_counterexample`, `erratum_t3_endpoint_counterexample`, `erratum_t3_neg_limit_counterexample`, `erratum_charSum_odd_counterexample`, `erratum_charSum_factorization_counterexample`, `erratum_t2_mode_exceeds_bound`, `erratum_cdf_limit_t3_x1_counterexample`, `erratum_cdf_limit_t3_x0_counterexample`, `erratum_shifted_charFun_missing_I_counterexample`, `joint_intended_domain_nonvacuity` |
