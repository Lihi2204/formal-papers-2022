# Formalization of `arXiv:2205.08793v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tipaluck Krityakierne and Thotsaporn Aek Thanatipanonda, *"No Feedback? No Worries! The art of guessing the right card"* (`arXiv:2205.08793v1`, compiled source `card2.tex`), isolated inside `namespace Papers.arxiv_2205_08793` and exported via `Papers/arxiv_2205_08793.lean`.

## Formalization Notes

The notes below record four statement discrepancies observed in the compiled LaTeX source `card2.tex` (`arXiv:2205.08793v1`) together with the corresponding compiling Lean 4 counterexamples and amended statements in `Papers.arxiv_2205_08793` (all verified under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`).

### 1. Expectation Operator Inside the Sum in the Lyapunov CLT (`card2.tex`, line 732)

- **Source statement**: In Theorem 5 (Lyapunov CLT, `card2.tex`, lines 717–734), the conclusion display is written as
  $$\frac{1}{s_n}\sum_{i=1}^n E(X_i - \mu_i) \stackrel{d}{\longrightarrow} N(0, 1).$$
- **Note**: Because $\mu_i = E(X_i)$, every expectation $E(X_i - \mu_i) = 0$, so the literal expression is identically $0$ even when all hypotheses hold and $s_n > 0$ for $n \ge 1$. The intended random variable inside the sum is $X_i - \mu_i$ without $E$.
- **Lean witness and repair** ([`LyapunovBinomial.lean`](Papers/arxiv_2205_08793/LyapunovBinomial.lean)):
  - Counterexample: `exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation` constructs an i.i.d. sequence of fair Bernoulli trials on `Measure.infinitePi` satisfying independence, square-integrability, positive cumulative variance $s_n = \sqrt{n}/2 > 0$ ($n \ge 1$), and Lyapunov's $\delta = 1$ condition, for which the literal expectation sum fails to converge in distribution to `gaussianReal 0 1`.
  - Amended statement: `tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov` proves convergence in distribution to `gaussianReal 0 1` for $\frac{1}{s_n}\sum_{i=1}^n (X_i - \mu_i)$.

### 2. Boundary Conditions in Corollary 7 (`card2.tex`, lines 811–825)

- **Source statement**: Corollary 7 is stated for every fixed $k \ge 1$ and $t = 1, 2, 3, \dots, 2^k$ as $n \to \infty$ as
  $$p_{L_t} \stackrel{d}{\longrightarrow} N(\mu_t, \sigma_t^2)$$
  without repeating the side condition (discussed in the preceding boxed paragraph on lines 787–809) that $i \to \infty$ (for $t = 1$) and $n - i \to \infty$ (for $t = 2^k$), and without standardizing $(S_{L_t} - \mu_t)/\sigma_t$ when $\mu_t, \sigma_t$ depend on $n$.
- **Note**: When $i$ remains bounded as $n \to \infty$, the boundary component $p_{[1,\dots,1]}$ ($t = 1$, i.e. `t = 0` in `Fin (2 ^ k)`) stays a fixed shifted binomial $\mathrm{Binomial}(i - 1, 2^{-k}) + 1$ with constant variance $\sigma_1^2 > 0$ (for $i \ge 2$) and does not converge to a normal law (analogously for $p_{[2,\dots,2]}$ when $n - i$ remains bounded).
- **Lean witness and repair** ([`ComponentPeaks.lean`](Papers/arxiv_2205_08793/ComponentPeaks.lean)):
  - Counterexample: `cor_clt_boundary_fixed_pos_not_tendsto` shows that for every $k \ge 1$ and fixed $i_{\mathrm{tex}} = 2$ (`i = ⟨1, _⟩`) with $n_r = r + 2 \to \infty$, the boundary law `S_{L_0}` has constant positive variance $\sigma_0^2 = 2^{-k}(1 - 2^{-k}) > 0$ and its standardization does not converge in distribution to `gaussianReal 0 1`.
  - Amended statements: `tendstoInDistribution_bisectionComponent_interior` proves standardized convergence to `gaussianReal 0 1` unconditionally for all interior leaves $0 < t < 2^k - 1$ uniformly over positions $i$, while `tendstoInDistribution_bisectionComponent_zero` and `tendstoInDistribution_bisectionComponent_last` prove boundary convergence under $i_r \to \infty$ and $n_r - 1 - i_r \to \infty$, respectively.

### 3. Variance Divergence Condition for Peak-Height Scaling in Proposition 8 (`card2.tex`, lines 864–885)

- **Source statement**: Proposition 8 states that for $t = 1, \dots, 2^k$, the height of the peak of $p_{L_t}$ when $n$ is large is approximately $(\sigma_t \sqrt{2\pi})^{-1}$, without explicitly stating $\sigma_t^2 \to \infty$ in the proposition header.
- **Note**: For bounded-index boundary components (where $\sigma_t^2$ stays bounded as $n \to \infty$), $(\sigma_t \sqrt{2\pi})^{-1}$ does not match the discrete binomial peak as $n \to \infty$, although the second conclusion identifying the highest-peak component $p_{L^*}$ remains true for all $i \in \{1, \dots, n\}$ and all sufficiently large $n \ge N_0(k)$ (as noted on lines 934–935).
- **Lean witness and repair** ([`ComponentPeaks.lean`](Papers/arxiv_2205_08793/ComponentPeaks.lean)):
  - Counterexample: `prop_highest_peak_boundary_fixed_pos_gap` proves that for $k = 1$, $t_{\mathrm{tex}} = 1$ (`t = 0`), and fixed $i_{\mathrm{tex}} = 2$, for every $n \ge 2$ the variance equals $\sigma_0^2 = 1/4 > 0$ and the exact peak equals $1/2$, differing from $(\sigma_0 \sqrt{2\pi})^{-1}$ by strictly more than $1/6$.
  - Amended statements: `abs_componentPeak_sub_inv_std_sqrt_two_pi_le` and `tendsto_std_mul_componentPeak` establish the $(\sigma_t \sqrt{2\pi})^{-1}$ peak approximation under $\sigma_t^2 \ge 1$ and $\sigma_t^2 \to \infty$, respectively, while `eventually_componentPeak_bisectionWord_le` establishes highest-peak dominance across all positions $i$ for $n \ge N_0(k)$.

### 4. Boxed Bottom-Half Floor Expression at Dyadic Tie Positions (`card2.tex`, line 967 vs. lines 978–980)

- **Source statement**: The boxed summary of $\mathcal{G}^*$ (`card2.tex`, lines 966–967) writes:
  - for $i \le \lfloor (n + 1)/2 \rfloor$, $j^*_i = \lfloor i / 2^k \rfloor + 1$;
  - for $i \ge \lceil (n + 1)/2 \rceil$, $j^*_i = \lfloor (n - i + 1)(1 - 2^{-k}) \rfloor + i$.
  Immediately below (lines 978–980), the explicit optimal sequence for the bottom half is written in reverse-symmetric form ending with $2^k - 1$ copies of $n$, preceded by $2^k$ copies of $n - 1, n - 2, \dots$ (equivalently, $j^*_i = n - \lfloor (n + 1 - i) / 2^k \rfloor$).
- **Note**: Whenever $2^k \mid (n + 1 - i)$, the two formulas disagree by $1$: the literal floor formula on line 967 evaluates to $n + 1 - (n + 1 - i)/2^k$ while the reverse-symmetric sequence on lines 978–980 evaluates to $n - (n + 1 - i)/2^k$. At those dyadic boundary positions, the rightmost mixture component $p_{[2,\dots,2]}$ ties between the two adjacent cards, whereas all remaining $2^k - 1$ mixture components strictly favor the card in the reverse-symmetric sequence. (Even for $k = 1, n = 4, i = 3$, line 967 gives $4$, whereas matrix $M$ on line 276 and line 350 give $j^*_3 = 3$.)
- **Lean witness and repair** ([`StrategyBounds.lean`](Papers/arxiv_2205_08793/StrategyBounds.lean), [`OptimalStrategyMain.lean`](Papers/arxiv_2205_08793/OptimalStrategyMain.lean)):
  - Counterexample: `boxed_bottom_formula_not_rowMax` proves for every $k \ge 1$ and $n \ge 2^{k+1}$ at position $i_{\mathrm{tex}} = n + 1 - 2^k$ (`i = ⟨n - 2 ^ k, _⟩`) that the literal floor expression on line 967 equals $n$ (`⟨n - 1, _⟩`), while card $n - 1$ (`⟨n - 2, _⟩`) has strictly higher probability in $(P^{(1)})^k$, so no strategy following line 967 at that position is row-maximal or optimal.
  - Formalized strategy and optimality: `optimalRiffleStrategy` implements the centrosymmetric sequence from lines 973–980, matching lines 978–980 (`card_filter_bottom_optimalRiffleStrategy_last`, `card_filter_bottom_optimalRiffleStrategy_interior`), and is proved optimal for $k = 1$ across all $n \in \mathbb{N}$ (`isRowMaxStrategy_one_optimalRiffleStrategy`, `isOptimalNoFeedbackStrategy_one_optimalRiffleStrategy`) and eventually optimal for every fixed $k \ge 1$ (`eventually_isRowMaxStrategy_optimalRiffleStrategy`, `eventually_isOptimalNoFeedbackStrategy_optimalRiffleStrategy`).

## Source & Attribution

- **Title**: *No Feedback? No Worries! The art of guessing the right card*
- **Author(s)**: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- **Copyright**: Copyright © 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08793 (`arXiv:2205.08793v1`, submitted 2022-05-18); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, lemma, proposition, theorem, corollary, and worked example in `card2.tex` is completely formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- Open Problem 1 (`card2.tex`, line 649), which asks for a combinatorial interpretation of the generating function $F_L(x)$, is an open research problem and is not claimed as a theorem.
- Four statement discrepancies found in the compiled source text (`card2.tex`, lines 732, 811–825, 864–885, and 967 vs. 979) are documented alongside compiling Lean counterexamples and amended statements in `## Formalization Notes`.
- Deck indices are represented 0-based via `i j : Fin n` (corresponding to 1-based $i_{\mathrm{tex}} = i.\mathrm{val} + 1$, $j_{\mathrm{tex}} = j.\mathrm{val} + 1$, and reversal `Fin.rev i` matching $n + 1 - i_{\mathrm{tex}}$), and depth-$k$ bisection leaves via `t : Fin (2 ^ k)` ($t_{\mathrm{tex}} = t.\mathrm{val} + 1$).

## Module Structure

1. [`RiffleMatrix.lean`](Papers/arxiv_2205_08793/RiffleMatrix.lean) — Sections 1–2:
   - Unbiased Gilbert–Shannon–Reeds (GSR) 1-step and $k$-step shuffle laws `rifflePMF`, `iteratedRifflePMF` built on `PaperLib.Combinatorics.RiffleShuffle.Biased` (`rifflePMF_one_toReal`, `rifflePMF_ne_one_toReal_eq_or`).
   - Transition matrices $P^{(1)}$ (`oneRiffleProb`, `riffleProbMatrix`) and $P^{(k)} = (P^{(1)})^k$, concrete $n = 4$ frequency matrix check `sixteen_smul_riffleProbMatrix_four`, double stochasticity (`sum_oneRiffleProb_right`, `sum_oneRiffleProb_left`, `sum_riffleProbMatrix_pow_*`), and centrosymmetry (`oneRiffleProb_rev`, `riffleProbMatrix_pow_rev`).
   - Deterministic and randomized no-feedback guessing strategies (`NoFeedbackStrategy`, `RandNoFeedbackStrategy`, `noFeedbackExpectedCorrect`, `randNoFeedbackExpectedCorrect`, `optimalNoFeedbackExpected`), linearity of expectation (`noFeedbackExpectedCorrect_eq_sum`), and row-maximum optimality (`isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy`).
   - $2^k$-component mixture decomposition (`riffleBranchEntry`, `riffleBranchMatrix`, `branchPathMatrix`, `branchComponentProb`, `bisectionWord`, `riffleProbMatrix_pow_apply_eq_avg_bisection`), generating polynomials $F_L(x)$ (`branchGenPoly`, `eval_one_branchGenPoly`), recursive binomial operators $T_1, T_2$ (`sum_lower_bisectionPoly`, `sum_upper_bisectionPoly`), and the generating function formula (`branchGenPoly_bisectionWord`, `branchGenPoly_pair_examples`).
2. [`LyapunovBinomial.lean`](Papers/arxiv_2205_08793/LyapunovBinomial.lean) — Section 3 (probabilistic & mode foundations):
   - Witness to the literal expectation-sum display in the Lyapunov CLT (`exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation`) and repaired sequential Lyapunov CLT (`tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov`) via `PaperLib.Probability.CentralLimitTheorem.LindebergFeller`.
   - Exact third central absolute moment for Bernoulli laws (`integral_abs_sub_cube_of_hasLaw_bernoulli`), Lyapunov condition at $\delta = 1$ (`tendsto_lyapunov_bernoulli_of_tendsto_sum_var_atTop`), Bernoulli and triangular-array Poisson–binomial CLTs (`tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop`).
   - Independent two-binomial sum law (`hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial`) and CLT (`tendstoInDistribution_add_binomial_of_tendsto_or`).
   - Binomial unimodality, exact mode $\lfloor (m + 1) q \rfloor$ (`isDiscreteMode_binomial_floor_add_one`), trial-monotonicity (`binomial_max_le_of_le`), and shifted boundary modes (`isDiscreteMode_map_add_one_binomial_inv_two_pow`, `isDiscreteMode_map_add_binomial_one_sub_inv_two_pow`).
3. [`PoissonBinomialLocal.lean`](Papers/arxiv_2205_08793/PoissonBinomialLocal.lean) — Section 3 quantitative local-limit bounds:
   - Two-sided Bernstein concentration inequality (`poissonBinomialMeasure_abs_sub_ge_le_bernstein`).
   - Explicit $200 / v$ Fourier-analytic Gaussian local approximation (`abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le`, `poissonBinomialMeasure_real_singleton_le_inv_sqrt`).
   - Sharp $1000 / (v \sqrt{v})$ Stirling–Kullback–Leibler near-mode binomial approximation (`abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one`).
4. [`ComponentPeaks.lean`](Papers/arxiv_2205_08793/ComponentPeaks.lean) — Sections 3–5 (component laws, CLTs, and peak dominance):
   - Shifted Poisson–binomial representation of $S_{L_t}$ (`bisectionShiftedParams`, `hasLaw_add_one_bisectionShiftedParams`, `riffleProbMatrix_pow_apply_eq_avg_poissonBinomial`) and worked example $k = 2, i = 15, n = 40$ (`branchComponentProb_examples_forty_fifteen`).
   - Interior and conditional boundary CLTs (`tendstoInDistribution_bisectionComponent_interior`, `tendstoInDistribution_bisectionComponent_zero`, `tendstoInDistribution_bisectionComponent_last`) and fixed-position boundary counterexample (`cor_clt_boundary_fixed_pos_not_tendsto`).
   - Linear mean spacing (`bisectionComponentMean_sub`), exponential tail separation (`branchComponentProb_bisectionWord_le_exp_of_half_gap`), quantitative Gaussian peak scaling (`abs_componentPeak_sub_inv_std_sqrt_two_pi_le`, `tendsto_std_mul_componentPeak`), fixed-position peak-approximation gap witness (`prop_highest_peak_boundary_fixed_pos_gap`), and uniform highest-peak dominance (`exists_interior_componentPeak_gap`, `eventually_componentPeak_bisectionWord_le`).
5. [`StrategyBounds.lean`](Papers/arxiv_2205_08793/StrategyBounds.lean) — Sections 1 and 6 (explicit strategy $\mathcal{G}^*$ and mode sums):
   - Centrosymmetric strategy `optimalRiffleStrategy`, run-length block multiplicities (`card_filter_top_optimalRiffleStrategy_*`, `card_filter_bottom_optimalRiffleStrategy_*`), and exact $k = 1$ optimality for all $n \in \mathbb{N}$ (`isRowMaxStrategy_one_optimalRiffleStrategy`, `isOptimalNoFeedbackStrategy_one_optimalRiffleStrategy`).
   - Counterexample to the literal boxed bottom-half floor expression at dyadic tie positions (`boxed_bottom_formula_not_rowMax`), plus tie-breaking and midpoint-coupling inequalities (`riffleProbMatrix_pow_pred_mode_le_mode`, `riffleProbMatrix_pow_even_mid_rev_le`).
   - Telescoping bounds (`sum_inv_mul_sqrt_le_three`, `abs_sum_inv_sqrt_sub_two_mul_sqrt_le`) and $\mathcal{O}(1)$ cumulative binomial mode-sum asymptotics (`exists_bound_sum_binomial_dyadicProb_mode`).
6. [`OptimalStrategyMain.lean`](Papers/arxiv_2205_08793/OptimalStrategyMain.lean) — Sections 1 and 6 (main theorems):
   - Eventual row-maximality and expected-score optimality of `optimalRiffleStrategy k n` for every fixed $k \ge 1$ (`eventually_isRowMaxStrategy_optimalRiffleStrategy`, `eventually_isOptimalNoFeedbackStrategy_optimalRiffleStrategy`).
   - Main Theorem (Theorem 9): uniform $\mathcal{O}(1)$ bound and `=O[atTop]` expansion $\frac{2\sqrt{n}}{\sqrt{(2^k - 1)\pi}} + \mathcal{O}(1)$ (`main_asymptotic_expectedCorrect_optimalRiffleStrategy`, `main_asymptotic_optimalNoFeedbackExpected`, `main_isBigO_optimalNoFeedbackExpected`).
   - Ciucu's 1998 theorem (Theorem 1, $k = 1$): `ciucu_1998_expectedCorrect_optimalRiffleStrategy`, `ciucu_1998_optimalNoFeedbackExpected`, `ciucu_1998_isBigO`.
