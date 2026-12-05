# The Statistical Analysis for Sombor Indices in a Random Polygonal Chain Networks

Lean 4 formalization of the mathematical definitions, propositions, theorems, and corollaries of:

- **Title**: *The statistical analysis for Sombor indices in a random polygonal chain networks*
- **Authors**: Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng
- **Source**: `arXiv:2210.12726v1` (submitted 23 October 2022)

## Formalization Notes

The notes below record algebraic, display, and formulation discrepancies identified in the compiled LaTeX source (`test.tex`, `arXiv:2210.12726v1`) of Jia-Bao Liu, Ya-Qian Zheng, and Xin-Bei Peng, *The statistical analysis for Sombor indices in a random polygonal chain networks*, together with concrete Lean counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean) and the exact amended statements proved in the formalization.

---

### 1. Lemma 2.3 and Theorem 2.4 (Section 2, `test.tex`, lines 196–221 & 264)

- **Lemma 2.3 (specialization)**: The source states general linearity of expectation and variance for affine transforms `AX + b` of arbitrary random vectors. In [RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean), `integral_linear_multinomialMeasure` and `variance_linear_multinomialMeasure` formalize the scalar affine functional case `(∑ i, w i * k i) + c` for multinomial random vectors `k ~ M(m, p)`, which is the exact form applied in Theorems 2.4 and 4.1.
- **Theorem 2.4 (`test.tex`, lines 211–221)**: The theorem display writes `SO(PC_n)` instead of `SO_a(PC_n)` on the first line and prints `(A, B, C) = (A_1 - A_2, A_2, -2A_2 + SO_a(PC_n))` on line 219 (where `SO_a(PC_n)` is a typo for `SO_a(PC_2)`, and the proof on line 264 sets `C = SO_a(PC_2)` for the `(n - 2)` parameterization, or equivalently `C = -2A_2 + SO_a(PC_2)` for the `n` parameterization `AX + Bn + C`).
- **Formalization**: The formalization repairs this intercept to the exact `SO_a(PC_2)` value (`2 * linearCoeffB l a + constCoeffC a`) and establishes the deterministic decomposition, expectation, and variance for all `n ≥ 2`, `l ≥ 4`, and `a : ℝ` in `shiftedSomborIndex_polygonalChainGraph` ([PolygonalChain.lean](Papers/arxiv_2210_12726/PolygonalChain.lean)), `hasLaw_typeOneCount_binomial`, `integral_generalSomborIndex_randomChain_eq`, and `variance_generalSomborIndex_randomChain_eq` (alongside the three-type `l / 2 = 3` specialization `integral_generalSomborIndex_randomChain_three_types` in [RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean)).

---

### 2. Corollary 3.2 (Section 3, `test.tex`, lines 295–317 & 342)

- **Source statement (`arXiv:2210.12726v1`)**: For a random `(2k + 1)`-polygonal chain (`k ≥ 2`, `n > 2`, `X ~ B(n - 2, p_1)`), the display of Corollary 3.2 writes `SO_a(PC_n) = A X + B n + C` with
  $$A = 2\sqrt{2}|2 - a| + \sqrt{2}|3 - a| + 2v_1, \quad B = \sqrt{2}(2k - 3)|2 - a| + \sqrt{2}|3 - a| + v_1, \quad C = 4\sqrt{2}|2 - a| - \sqrt{2}|3 - a| + 8v_1,$$
  and specializes `a = 0` to `SO(PC_n) = (6\sqrt{2} + 2\sqrt{13})X + (4\sqrt{2}k - 3\sqrt{2} + \sqrt{13})n + 5\sqrt{2} + 8\sqrt{13}` (with analogous formulas for `SO_{red}` and `SO_{avr}`, and `2|E|/|V| = \frac{4n(k+1)+2}{n(2k+1)}` on line 342).
- **Note**: In the proof (lines 322–340), `A = A_1 - A_2`, `B = A_2`, and `C = -2A_2 + SO_a(PC_2)` are computed from `A_1 = (2k - 2)\sqrt{2}|2 - a| + 2\sqrt{2}|3 - a| + 2v_1`, `A_2 = (2k - 3)\sqrt{2}|2 - a| + \sqrt{2}|3 - a| + 4v_1`, and `SO_a(PC_2) = (4k - 2)\sqrt{2}|2 - a| + \sqrt{2}|3 - a| + 4v_1`. Combining those exact expressions yields
  $$A = \sqrt{2}|2 - a| + \sqrt{2}|3 - a| - 2v_1, \quad B = (2k - 3)\sqrt{2}|2 - a| + \sqrt{2}|3 - a| + 4v_1, \quad C = 4\sqrt{2}|2 - a| - \sqrt{2}|3 - a| - 4v_1,$$
  and `2|E(PC_n)|/|V(PC_n)| = \frac{4n(k+1)-2}{n(2k+1)}`.
- **Counterexample and formalization**: `counterexample_corollary_3_2` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) shows that for `k = 2` (`l = 5`), `n = 3`, `a = 0`, and `ω = fun _ ↦ 0` (`X = 1`), `SO(PC_3) = 25\sqrt{2} + 6\sqrt{13}`, whereas the printed formula gives `26\sqrt{2} + 13\sqrt{13}`. The exact formulas are proved in `shiftedSomborIndex_polygonalChainGraph` ([PolygonalChain.lean](Papers/arxiv_2210_12726/PolygonalChain.lean)) and `averageDegree_polygonalChainGraph` ([RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean)).

---

### 3. Corollary 3.3 (Section 3, `test.tex`, lines 346–368)

- **Source statement (`arXiv:2210.12726v1`)**: For a random `2k`-polygonal chain (`k ≥ 2`, `n > 2`), the display of Corollary 3.3 writes
  $$A = 2\sqrt{2}|2 - a| - 2v_1, \qquad C = \sqrt{2}|2 - a| - \sqrt{2}|3 - a| - 4v_1,$$
  and prints `SO(PC_n) = (2\sqrt{2} - 2\sqrt{13})X + (4\sqrt{2}k + 4\sqrt{13} - 3\sqrt{2})n - \sqrt{2} - 4\sqrt{13}` and `SO_{red}(PC_n) = (\sqrt{2} - 2\sqrt{5})X + (2k - 1)\sqrt{2}n + 4\sqrt{5}n - \sqrt{2}k - 4\sqrt{5}`.
- **Note**: Subtracting `A_2` from `A_1` on lines 381–385 gives `A = \sqrt{2}|2 - a| + \sqrt{2}|3 - a| - 2v_1` (the `+\sqrt{2}|3 - a|` term was dropped in the display), and `-2A_2 + SO_a(PC_2)` gives `C = 4\sqrt{2}|2 - a| - \sqrt{2}|3 - a| - 4v_1` (`4\sqrt{2}` rather than `\sqrt{2}`).
- **Counterexample and formalization**: `counterexample_corollary_3_3` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) shows that for `k = 2` (`l = 4`), `n = 3`, `a = 0`, and `ω = fun _ ↦ 0` (`X = 1`), `SO(PC_3) = 19\sqrt{2} + 6\sqrt{13}`, whereas the printed formula gives `16\sqrt{2} + 6\sqrt{13}`. The exact formula is proved in `shiftedSomborIndex_polygonalChainGraph` ([PolygonalChain.lean](Papers/arxiv_2210_12726/PolygonalChain.lean)).

---

### 4. Theorem 4.1 (Section 4, `test.tex`, lines 400–419)

- **Source statement (`arXiv:2210.12726v1`)**: Line 404 displays
  $$\mathbb{V}\mathbf{a}\mathbf{r}(\mathbb{G}_n) = \left(\sum_{i=1}^k A_i^2 p_i - \left(\sum_{i=1}^k A_i p_i\right)^2\right).$$
- **Note**: The factor `(n - 2)` is omitted in the theorem display (it appears in the proof on line 416, where `A_i^2` is also misprinted as `A_i`).
- **Counterexample and formalization**: `counterexample_theorem_4_1_variance` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) shows that for `l = 4`, `n = 4` (`n - 2 = 2`), `p = (1/2, 1/2)`, and `a = 0`, `Var(SO(PC_4)) = (102 - 20\sqrt{26})/2`, whereas the expression without `(n - 2)` equals `(102 - 20\sqrt{26})/4`. The exact identity is proved in `variance_generalSomborIndex_randomChain` ([RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean)).

---

### 5. Corollaries 4.2–4.3 and Table 1 (Section 4, lines 422–538; Section 6, lines 721–745)

- **Source statement (`arXiv:2210.12726v1`)**:
  - Corollary 4.2 (line 431) sets `A^2 = 3v_1^2 + 2|2 - a||3 - a| - 2\sqrt{2}(|2 - a| + |3 - a|)`, yielding `Var(SO(PC_n)) = (16\sqrt{26} + 84) p_1(1 - p_1)(n - 2)` and `Var(SO_{red}(PC_n)) = (8\sqrt{10} + 28)(n - 2)p_1(1 - p_1)` (repeated in Table 1, lines 732 and 734), and misprints the intercept `N` on line 430.
  - Corollary 4.3 (line 493) sets `P = (16a^2 - 72a + 84 - 8\sqrt{2}v_1|2 - a|) p_1(1 - p_1)`, yielding `Var(SO(PC_n)) = (84 - 16\sqrt{26}) p_1(1 - p_1)(n - 2)` and `Var(SO_{red}(PC_n)) = (28 - 16\sqrt{10})(n - 2)p_1(1 - p_1)` (repeated in Table 1, lines 738 and 740), and misprints `N` on line 492 and `Var(SO_{avr}(PC_n))` on lines 528–531 (omitting `p_1(1 - p_1)(n - 2)`).
- **Note**: For every `l ≥ 4`, the slope coefficient is `A(a) = \sqrt{2}|2 - a| + \sqrt{2}|3 - a| - 2v_1`, so `A(0)^2 = (5\sqrt{2} - 2\sqrt{13})^2 = 102 - 20\sqrt{26}` and `A(1)^2 = (3\sqrt{2} - 2\sqrt{5})^2 = 38 - 12\sqrt{10}` for both odd and even polygon sizes. Likewise, the exact intercept is `C(a) - 2p_1 A(a) = (4 - 2p_1)\sqrt{2}|2 - a| - (1 + 2p_1)\sqrt{2}|3 - a| + (4p_1 - 4)v_1`.
- **Counterexample and formalization**: `counterexample_corollary_4_2_and_4_3_variance` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) disproves both printed variance constants at `n = 3`, `p = (1/2, 1/2)`, `a = 0`. The exact formulas are proved in `integral_and_variance_somborIndex_oddPolygonalChain`, `integral_and_variance_reducedSomborIndex_oddPolygonalChain`, `integral_and_variance_somborIndex_evenPolygonalChain`, `integral_and_variance_reducedSomborIndex_evenPolygonalChain`, and `integral_and_variance_averageSomborIndex_randomChain` ([RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean)).

---

### 6. Section 5, Theorems 5.1–5.4 (lines 546–668)

- **Source statement (`arXiv:2210.12726v1`)**: The deterministic displays on lines 550–553 (`GPC_n`), 617–620 (`PPC_n`), and 650–652 (`COC_n`) repeat the Corollary 3.3 typos (`2\sqrt{2}|2 - a| - 2v_1` for `A(a)` and `\sqrt{2}|2 - a|` in `C(a)`), and Theorems 5.1–5.4 (lines 568–575, 596–608, 627–634, 659–666) inherit the Corollary 4.2/4.3 variance and intercept typos together with `(l - 3)` instead of `(l - 4)` in `B(l, a)` and minor factor typos (`\sqrt{2}|3 - a|` instead of `\sqrt{2}(1 + p_1)|3 - a|` in Theorems 5.1–5.3, `-5|2 - a|` instead of `-5\sqrt{2}|2 - a|` in Theorem 5.3, `-(2\sqrt{2p_1 + 6})|2 - a|` in Theorem 5.4, and `|2 - a| * |3 - a|` in place of `|2 - a| + |3 - a|` in the final factor of Theorem 5.4's variance display on line 665).
- **Counterexample and formalization**: `counterexample_section_5_theorems` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) disproves all four printed variance expressions at `n = 3`, uniform `p`, and `a = 0` (using the `+` form inherited from Corollary 4.2 / Theorem 5.2 in the `COC_n` conjunct). The exact formulas for `GPC_n`, `P_n`, `PPC_n`, and `COC_n` are proved in [SpecialChains.lean](Papers/arxiv_2210_12726/SpecialChains.lean).

---

### 7. Section 6, Theorem 6.1 and Proposition 6.2 (lines 676–717)

- **Theorem 6.1 (`test.tex`, lines 676–681)**: The source states "Let `X` obeys bernoulli distribution" without requiring `0 < p < 1`, and line 679 prints
  $$\lim_{n \to \infty} \sup_{a \in \mathbb{R}} \left| \mathbb{P}\left(\frac{X_n - np}{np(1-p)} \le a\right) - \int_{-\infty}^a \frac{1}{\sqrt{2\pi}} e^{\frac{t^2}{2}}\,dt \right| = 0.$$
  - **Note**: In addition to stating Bernoulli instead of a sequence of binomial random variables `X_m ~ Bin(m, q)` with `0 < q < 1` (as intended by the preceding paragraph on normal approximation to the binomial distribution), two display typos occur: (i) the standardization denominator is `np(1 - p)` instead of `\sqrt{np(1 - p)}`, and (ii) the Gaussian exponent is `+t^2/2` instead of `-t^2/2` (for which `\int_{-\infty}^a e^{t^2/2}\,dt` diverges).
  - **Counterexample and formalization**: `counterexample_theorem_6_1_denominator` ([ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean)) shows that with denominator `np(1 - p)`, for `X_n ~ Bin(n, 1/2)` and `a = 2`, every realization `k ≤ n` satisfies `(k - n/2)/(n/4) ≤ 2`, so `\mathbb{P}((X_n - np)/(np(1-p)) \le 2) = 1` for all `n ≥ 1`, while `\Phi(2) < 1`. The repaired De Moivre–Laplace theorem for `X_m ~ Bin(m, q)` with `0 < q < 1`, denominator `\sqrt{m q(1 - q)}`, and standard normal law `gaussianReal 0 1` is proved in `tendsto_sSup_binomial_sub_cdf_gaussianReal` ([Asymptotics.lean](Papers/arxiv_2210_12726/Asymptotics.lean)).
- **Proposition 6.2 (`test.tex`, lines 687–717, Eqs. `(6.20)–(6.24)`)**:
  - **Note**: Equations `(6.20)–(6.24)` repeat the `+t^2/2` sign error in the Gaussian integral, and the statement omits the non-degeneracy hypotheses needed for `Var(SO_a(PC_n)) > 0`. Specifically, `Var(SO_a(PC_n)) = (slopeCoeffA a)^2 (n - 2) p_1 (1 - p_1)` vanishes if `p_1 ∈ {0, 1}` or if `slopeCoeffA a = 0` (which occurs at `a = 5/2`).
  - **Formalization**: `tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal` and its four special-chain corollaries in [Asymptotics.lean](Papers/arxiv_2210_12726/Asymptotics.lean) repair the target distribution to `gaussianReal 0 1` and add the explicit non-degeneracy hypotheses `0 < p_1 < 1` and `slopeCoeffA a ≠ 0` (i.e., `a ≠ 5/2`), handling both positive and negative values of `slopeCoeffA a` via standard Gaussian CDF symmetry.

## Source & Attribution

- **Original Work**: *The statistical analysis for Sombor indices in a random polygonal chain networks*, by Jia-Bao Liu, Ya-Qian Zheng, and Xin-Bei Peng, copyright (c) 2022 the author(s), available at https://arxiv.org/abs/2210.12726 (`arXiv:2210.12726v1`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal text at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind; see Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `arXiv:2210.12726v1` by translating its graph-theoretic constructions, probabilistic models, moment derivations, and asymptotic theorems into machine-checked Lean 4 proofs. No endorsement of this adaptation by the original authors is implied.

## Scope

All definitions and theorems are formalized inside `namespace Papers.arxiv_2210_12726` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Graph-theoretic & probabilistic carriers**: Deterministic `l`-polygonal chains (`l ≥ 4`, `n ≥ 1`) are realized as concrete simple graphs `polygonalChainGraph l n hl ω : SimpleGraph (Fin n × Fin l)`, evaluated via `SimpleGraph.shiftedSomborIndex` (`PaperLib.Combinatorics.SimpleGraph.SomborIndex`). Random chains are modeled by the i.i.d. categorical product measure `randomChainMeasure n p` on `Fin (n - 2) → Fin k` for any probability simplex `p : Convexity.StdSimplex NNReal (Fin k)`.
- **Asymptotic normality**: Section 6 (`Theorem 6.1` and `Proposition 6.2`) is proved in Kolmogorov distance via the quantitative standardized i.i.d. Berry–Esseen theorem (`ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`) and standard Gaussian CDF symmetry (`TauCeti.Probability.cdf_gaussianReal_zero_one_neg`).
- **Repaired display formulas**: Several algebraic, non-degeneracy, and typesetting slips in `arXiv:2210.12726v1` (in Theorem 2.4, Corollaries 3.2–3.3, Theorem 4.1, Corollaries 4.2–4.3, Theorems 5.1–5.4, Theorem 6.1, Proposition 6.2, and Table 1) are documented with concrete Lean counterexamples in `## Formalization Notes` and proved in their exact corrected forms.

## Module & Section Mapping

| Paper Section (`arXiv:2210.12726v1`) | Lean Module | Key Declarations (`Papers.arxiv_2210_12726`) |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`Definition 2.1`, deterministic backbone) | [PolygonalChain.lean](Papers/arxiv_2210_12726/PolygonalChain.lean) | `bridgeTarget`, `polygonalChainGraph`, `card_vertices_polygonalChainGraph`, `card_edges_polygonalChainGraph`, `degree_polygonalChainGraph_mem`, `slopeCoeffA`, `linearCoeffB`, `constCoeffC`, `shiftedSomborIndex_polygonalChainGraph_eq_sum`, `shiftedSomborIndex_polygonalChainGraph` |
| Section 2 (`Definition 2.1`, `Propositions 2.1–2.2`, `Lemma 2.3`, `Theorem 2.4`), Section 3 (`Theorem 3.1`, `Corollaries 3.2–3.3`), Section 4 (`Theorem 4.1`, `Corollaries 4.2–4.3`) | [RandomChain.lean](Papers/arxiv_2210_12726/RandomChain.lean) | `randomChainMeasure`, `hasLaw_sum_multinomialMeasure`, `hasLaw_coord_of_hasLaw_multinomialMeasure`, `integral_linear_multinomialMeasure`, `variance_linear_multinomialMeasure`, `hasLaw_typeCount_multinomialMeasure`, `hasLaw_typeOneCount_binomial`, `integral_generalSomborIndex_randomChain_three_types`, `integral_generalSomborIndex_randomChain`, `variance_generalSomborIndex_randomChain`, `integral_and_variance_somborIndex_oddPolygonalChain`, `integral_and_variance_reducedSomborIndex_oddPolygonalChain`, `integral_and_variance_somborIndex_evenPolygonalChain`, `integral_and_variance_reducedSomborIndex_evenPolygonalChain`, `integral_and_variance_averageSomborIndex_randomChain` |
| Section 5 (`Theorems 5.1–5.4`: `GPC_n`, `P_n`, `PPC_n`, `COC_n`) | [SpecialChains.lean](Papers/arxiv_2210_12726/SpecialChains.lean) | `generalSomborIndex_polyominoChain`, `integral_and_variance_generalSomborIndex_polyominoChain`, `generalSomborIndex_pentachain`, `integral_and_variance_generalSomborIndex_pentachain`, `generalSomborIndex_polyphenylChain`, `integral_and_variance_generalSomborIndex_polyphenylChain`, `generalSomborIndex_cyclooctaneChain`, `integral_and_variance_generalSomborIndex_cyclooctaneChain` |
| Section 6 (`Theorem 6.1`, `Proposition 6.2`, Eqs. `(6.20)–(6.24)`) | [Asymptotics.lean](Papers/arxiv_2210_12726/Asymptotics.lean) | `tendsto_sSup_binomial_sub_cdf_gaussianReal`, `tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal`, `tendsto_sSup_generalSomborIndex_polyominoChain_sub_cdf_gaussianReal`, `tendsto_sSup_generalSomborIndex_pentachain_sub_cdf_gaussianReal`, `tendsto_sSup_generalSomborIndex_polyphenylChain_sub_cdf_gaussianReal`, `tendsto_sSup_generalSomborIndex_cyclooctaneChain_sub_cdf_gaussianReal` |
| Formalization notes disproofs (`arXiv:2210.12726v1`) | [ErrataCounterexamples.lean](Papers/arxiv_2210_12726/ErrataCounterexamples.lean) | `counterexample_corollary_3_2`, `counterexample_corollary_3_3`, `counterexample_theorem_4_1_variance`, `counterexample_corollary_4_2_and_4_3_variance`, `counterexample_section_5_theorems`, `counterexample_theorem_6_1_denominator` |
| Top-level export | [../arxiv_2210_12726.lean](Papers/arxiv_2210_12726/) | Re-exports all five modules above |
