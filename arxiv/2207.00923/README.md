# Wei Zhang, *On fractional sums of the divisor functions* (`arXiv:2207.00923v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Zhang, *On fractional sums of the divisor functions*, `arXiv:2207.00923v2` (2022; *International Journal of Number Theory*, 2023, DOI `10.1142/S1793042123500665`).

## Formalization Notes

This section records minor discrepancies and domain clarifications identified when formalizing the compiled LaTeX source `main.tex` (`arXiv:2207.00923v2`) of Wei Zhang, *On fractional sums of the divisor functions*.

### 1. Missing Minus Sign in Lemma 2.2 (`main.tex:228`)

- **Location**: `main.tex`, line 228 (`arXiv:2207.00923v2`, Section 2, Lemma 2.2).
- **Source statement**: With $\psi(x) = x - \lfloor x \rfloor - 1/2$ fixed by the floor identity in `main.tex:287-289`, Lemma 2.2 writes
  $$\psi^*(x) = \sum_{1 \le |h| \le H} (2\pi i h)^{-1} W\!\left(\frac{h}{H + 1}\right) e(h x)$$
  without the leading minus sign, and asserts $|\psi^*(x) - \psi(x)| \le \delta(x)$ (`main.tex:234-235`).
- **Discrepancy and counterexample**: Because the Fourier series of $\psi(x) = x - \lfloor x \rfloor - 1/2$ is $-\sum_{h \ne 0} (2\pi i h)^{-1} e(h x)$, omitting the leading minus sign reverses the sign of the approximant (approximating $-\psi(x)$ rather than $\psi(x)$). At $H = 1$ and $x = 1/4$, the unsigned polynomial evaluates to $(2\pi)^{-1} > 0$, while $\psi(1/4) = -1/4$ and $\delta(1/4) = 1/4$, giving
  $$\bigl|\psi^*_{\mathrm{unsigned}}(1, 1/4) - \psi(1/4)\bigr| = \frac{1}{2\pi} + \frac{1}{4} > \frac{1}{4} = \delta(1/4).$$
  This counterexample is formalized under standard Lean axioms as `Papers.arxiv_2207_00923.not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le` in `Papers/arxiv_2207_00923/Lemmas.lean`.
- **Repair and downstream impact**: Restoring the leading minus sign,
  $$\psi^*_H(x) = -\sum_{1 \le |h| \le H} (2\pi i h)^{-1} W\!\left(\frac{h}{H + 1}\right) e(h x)$$
  (matching Vaaler's Theorem 18 / Graham–Kolesnik Theorem A.6), makes the inequality $|\psi^*_H(x) - \psi(x)| \le \delta_H(x)$ hold unconditionally for all $H \in \mathbb{N}$ and $x \in \mathbb{R}$. The amended statements are proved in `Papers/arxiv_2207_00923/Lemmas.lean` (`lemma_z3_sawtooth_formula`, `lemma_z3_vaaler_approx`), and all downstream estimates—including equation (2.4), Theorem 1.1, and Remark 1—hold unchanged under this repair.

### 2. Domain Split and Complex Coefficient Norms in Lemma 2.1 (`main.tex:204-223`)

- **Location**: `main.tex`, lines 204–223 (`arXiv:2207.00923v2`, Section 2, Lemma 2.1).
- **Clarification on complex coefficients**: The source writes $a_{h,n} \le 1$ and $b_m \le 1$ for complex coefficients $a_{h,n}, b_m \in \mathbb{C}$; in `Papers/arxiv_2207_00923/Lemmas.lean`, these are formalized with the intended modulus bounds $\|a_{h,n}\| \le 1$ and $\|b_m\| \le 1$.
- **Domain split on $X$ and $\varepsilon$**: The literal statement simultaneously quantifies over all $X > 0$ and arbitrary $\varepsilon > 0$ with an overall factor $X^\varepsilon$ on the right-hand side. When $\varepsilon > 1/2$, every term on the right-hand side multiplied by $X^\varepsilon$ vanishes as $X \to 0^+$, whereas the trilinear sum $S_0(1, 1, 1)$ can have modulus $1$. Matching the paper's Section 1 convention that $\varepsilon > 0$ is arbitrarily small (as well as the $X \ge 1$ regime used in applications), `Papers/arxiv_2207_00923/Lemmas.lean` provides the bound in two complementary forms: `lemma_LWY` for all $X > 0$ with $0 < \varepsilon \le 1/2$, and `lemma_LWY_of_one_le` for all $X \ge 1$ with arbitrary $\varepsilon > 0$. All downstream estimates hold unchanged.

## Source & Attribution

- **Title**: *On fractional sums of the divisor functions*
- **Author(s)**: Wei Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.00923 (`arXiv:2207.00923v2`); DOI: https://doi.org/10.1142/S1793042123500665; *International Journal of Number Theory* (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional main results**:
  - **Theorem 1.1** (`main.tex:165-175`): for every $k \in \mathbb{N}$ and $\varepsilon > 0$,
    $$S_{\tau_k}(x) = \sum_{n \le x} \tau_k(\lfloor x / n \rfloor) = \sum_{n = 1}^{\infty} \frac{\tau_k(n)}{n(n + 1)}\, x + O\!\left(x^{9/19 + \varepsilon}\right)$$
    (`Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub` and its complex-valued form `isBigO_fractionalSum_divisorCount_sub_complex`), together with the comparison $9/19 \le (5k - 1)/(10k - 1)$ for $k \ge 2$ (strict for $k \ge 3$, `nine_div_nineteen_le_lwy_exponent` and `nine_div_nineteen_lt_lwy_exponent`).
  - **Section 1 Wu–Zhai bound** (`main.tex:78-91`): `isBigO_fractionalSum_sub_mul_wu_zhai` and `isBigO_fractionalSum_sub_mul_wu_zhai_real`.
  - **Section 2 Lemmas 2.1, 2.2 (repaired), and 2.3** (`main.tex:204-246`): `lemma_LWY`, `lemma_LWY_of_one_le`, `lemma_z3_weight_formula`, `lemma_z3_sawtooth_formula`, `lemma_z3_error_formula`, `lemma_z3_error_nonneg`, `lemma_z3_vaaler_approx`, `lemma_z2`, and `lemma_z2_finiteJet`.
  - **Remark 1(a)** (`main.tex:177-183`): `isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair` and `isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair_complex` for any finite-jet exponent pair $(\kappa, \lambda)$.
  - **Remark 1(b) van der Corput $BA^5$ bound** (`main.tex:184-187`): the exact process computation `vanDerCorputB_iterate_five_bourgain` ($BA^5(13/84, 55/84) = (1653/3494, 1760/3494)$), balanced exponent `exponentPairTheta_bourgain_BA5` ($\theta(1653/3494, 1760/3494) = 7774/16415 < 9/19$ via `bourgain_BA5_lt_nine_div_nineteen`), the finite-jet exponent pair `isFiniteJetExponentPair_bourgain_BA5`, and the asymptotic bound `isBigO_fractionalSum_divisorCount_sub_of_bourgain_BA5` ($S_{\tau_k}(x) = C_{\tau_k} x + O(x^{7774/16415 + \varepsilon})$), proved unconditionally from Bourgain's (2017, Theorem 6) exponent-pair megatheorem (`CircleMethod.isGKExponentPair_bourgain`) and the proved van der Corput $BA^5$ process.
- **Explicit conjecture-conditioned result**:
  - **Remark 1(c)** (`main.tex:188-194`): `isBigO_fractionalSum_divisorCount_sub_of_conjecture` proving $S_{\tau_k}(x) = C_{\tau_k} x + O(x^{7/15 + \varepsilon})$ under the explicit open-conjecture hypothesis `CircleMethod.FiniteJetExponentPairConjecture`.
- **Note**: Minor source discrepancies and domain clarifications in Lemma 2.1 (`main.tex:204-223`) and Lemma 2.2 (`main.tex:228`) are documented in `## Formalization Notes`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `CircleMethod.FiniteJetExponentPairConjecture` in `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub_of_conjecture` (Remark 1(c)).

## Module Map

All declarations in `Papers/arxiv_2207_00923/` are scoped inside `namespace Papers.arxiv_2207_00923`.

| Module | Contents | Source lines (`main.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2207_00923/Defs.lean` | `fractionalSum`, `fractionalConst`, `divisorCount` ($\tau_k$), divisor bounds, convergence of $C_{\tau_k}$, base cases $k = 0, 1$ | 70–91, 126, 165–175 |
| `Papers/arxiv_2207_00923/HyperbolaReduction.lean` | Hyperbola split $S_{f,1} + S_{f,2}$, floor-fiber summation, master sawtooth reduction (equation (2.3)), dyadic shell decomposition | 260–297 |
| `Papers/arxiv_2207_00923/WuZhai.lean` | Complex- and real-valued Wu–Zhai fractional sum asymptotic | 78–91 |
| `Papers/arxiv_2207_00923/DyadicDecomposition.lean` | Vaaler sawtooth reduction (equation (2.4)), $k$-tuple dyadic box decomposition, Case I estimate, Case II/III bilinear splitting | 298–389 |
| `Papers/arxiv_2207_00923/Lemmas.lean` | Lemma 2.1, Lemma 2.2 (formalization note counterexample + repair), Lemma 2.3 | 204–246 |
| `Papers/arxiv_2207_00923/ProductSeparation.lean` | Balanced exponent $\theta(\kappa, \lambda)$ and Vaaler product separation for arbitrary upper cutoff | 177–194, 348–388 |
| `Papers/arxiv_2207_00923/BilinearEstimate.lean` | Case II & III bilinear exponential-sum bound via Lemma 2.1 and uniform dyadic shell sawtooth bound | 348–396 |
| `Papers/arxiv_2207_00923/MainTheorem.lean` | Theorem 1.1, Liu–Wu–Yang comparison, and Remark 1(a)–(c) | 160–195, 389–396 |

Reusable paper-independent background was added/updated in `PaperLib/NumberTheory/ExponentialSum/`:
- `BourgainExponentPair.lean` (Bourgain's Theorem 6 exponent-pair megatheorem, unconditional base range and sharpness counterexamples, and the all-order exponent-pair corollary)
- `Monomial/DoubleLargeSieve.lean` (double large sieve and perturbed trilinear monomial sums)
- `Monomial/ExponentPairProcess.lean` (equivalence of finite-jet and Graham–Kolesnik predicates, $A$- and $B$-processes, convex interpolation, monotonicity, and $(1/6, 2/3)$, $(1/14, 11/14)$, $(2/7, 4/7)$, $(1/9, 13/18)$ witnesses)
- `Monomial/MonomialSpacing.lean` (Robert–Sargos monomial spacing counts)
- `Monomial/JetExponentPair.lean` (finite-jet exponent pairs, $(0, 1)$ and $(1/2, 1/2)$ proofs, `ExponentPairConjecture`, `FiniteJetExponentPairConjecture`)
- `Monomial/PerturbedMonomialJet.lean` (perturbed monomial derivative jets for Weyl differencing)
- `Monomial/VaalerSawtooth.lean` (Vaaler's extremal trigonometric polynomials and indicator separation)
- `Monomial/TrilinearMonomialSum.lean` (Liu–Wu–Yang trilinear monomial exponential sum theorem)
