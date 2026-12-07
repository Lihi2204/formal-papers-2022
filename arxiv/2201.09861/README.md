# The Sharp Form of the Kolmogorov–Rogozin Inequality and a Conjecture of Leader–Radcliffe

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2201.09861v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external axioms or unproved hypotheses.

## Formalization Notes

Source: Tomas Juškevičius, *"The sharp form of the Kolmogorov–Rogozin inequality and a conjecture
of Leader–Radcliffe"*, `arXiv:2201.09861v1` (`KolmRogArxiv.tex`,
DOI: https://doi.org/10.1112/blms.13132).

All compiling counterexamples and amended statements below are formalized under standard Lean
axioms in `namespace Papers.arxiv_2201_09861`.

### 1. Scalar Rescaling Identity (`KolmRogArxiv.tex`, Section 1, line 138)

- **Compiled statement**: Line 138 writes that for any random variable $X$ and $a > 0$,
  $\mathcal{Q}_h(X) = \mathcal{Q}_{h / a}(a X)$.
- **Mathematical note**: Multiplying $X$ by $a > 0$ multiplies interval lengths by $a$, so the
  invariant identity is $\mathcal{Q}_h(X) = \mathcal{Q}_{a h}(a X)$ (equivalently,
  $\mathcal{Q}_{h}(a X) = \mathcal{Q}_{h / a}(X)$). For $X \sim \nu^2 = \mathrm{Unif}\{-1, 1\}$,
  $a = 1 / 2$, and $h = 2$, $\mathcal{Q}_2(X) = 1 / 2$ whereas
  $\mathcal{Q}_{2 / (1 / 2)}(\frac{1}{2} X) = \mathcal{Q}_4(\frac{1}{2} X) = 1$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2201_09861.not_levyConc_eq_levyConc_div_const_mul`
    (`Papers/arxiv_2201_09861/MainInequality.lean`).
  - Amended identities: `Papers.arxiv_2201_09861.levyConc_eq_levyConc_mul_const_mul`
    (`Papers/arxiv_2201_09861/MainInequality.lean`) and `ProbabilityTheory.levyConcHalfOpen_const_mul`
    (`PaperLib/Probability/Combinatorics/LevyConcentration.lean`).

### 2. Asymptotic Sharpness Constant After Corollary 1.4 (`KolmRogArxiv.tex`, Section 1, lines 168–172, )

- **Compiled statement**: Corollary 1.4 (, lines 166–170) states
  $\mathcal{Q}(X_1 + \cdots + X_n) \le \mathbb{P}(\eta_1 - \eta_2 \in \{0, 1\}) \le \sqrt{2 / (\pi \lambda)}$
  for independent copies $\eta_1, \eta_2 \sim \mathrm{Poisson}(\lambda)$ with
  $\lambda = \sum_{i = 1}^n (1 - \alpha_i)$, and line 172 remarks that *"the second inequality can
  be seen to be sharp as $\lambda \to \infty$ by the Local Limit Theorem."*
- **Mathematical note**: In Mattner and Roos (*Probab. Theory Relat. Fields* 139 (2007),
  Lemma 1.4), the parameter denotes the total variance $2\lambda$ of the symmetric Skellam
  difference $\eta_1 - \eta_2$ rather than the individual Poisson mean $\lambda$. Because
  $\mathrm{Var}(\eta_1 - \eta_2) = 2\lambda$, the sharp Gaussian upper bound for all $\lambda > 0$
  is $1 / \sqrt{\pi \lambda}$ (which implies the stated $\sqrt{2 / (\pi \lambda)}$ bound), and as
  $\lambda \to \infty$,
  $\sqrt{\pi \lambda} \, \mathbb{P}(\eta_1 - \eta_2 \in \{0, 1\}) \to 1$, so the ratio against
  $\sqrt{2 / (\pi \lambda)}$ converges to $1 / \sqrt{2} \neq 1$.
- **Lean declarations**:
  - Disproof of unit asymptotic ratio for $\sqrt{2 / (\pi \lambda)}$:
    `Papers.arxiv_2201_09861.tendsto_skellamMeasure_div_sqrt_two_div_pi` and
    `Papers.arxiv_2201_09861.not_tendsto_skellamMeasure_div_sqrt_two_div_pi_one`
    (`Papers/arxiv_2201_09861/Corollaries.lean`).
  - Sharp upper bound $1 / \sqrt{\pi \lambda}$, Corollary 1.4 bound $\sqrt{2 / (\pi \lambda)}$,
    and asymptotic sharpness $\sqrt{\pi \lambda} \, \mathbb{P}(\eta_1 - \eta_2 \in \{0, 1\}) \to 1$:
    `Papers.arxiv_2201_09861.skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul`
    (`Papers/arxiv_2201_09861/SkellamBounds.lean`),
    `Papers.arxiv_2201_09861.levyConc_sum_le_skellam_and_sqrt_two_div_pi`,
    `Papers.arxiv_2201_09861.levyConc_sum_le_poisson_sub_zero_one_and_sqrt`, and
    `Papers.arxiv_2201_09861.tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one`
    (`Papers/arxiv_2201_09861/Corollaries.lean`).

### 3. Section 6 Variance-Matching Conjecture (`KolmRogArxiv.tex`, Section 6, lines 333–338)

- **Compiled statement**: Section 6 formulates an open conjecture (`Conjecture 6.1`, lines 333–338)
  asking whether $\mathcal{Q}(T_1(\alpha_1) + \cdots + T_n(\alpha_n)) \le \mathcal{Q}(T_1(\alpha) + \cdots + T_n(\alpha))$
  whenever $\alpha$ matches the average variance of $T_1(\alpha_1), \dots, T_n(\alpha_n)$ (noting
  that $T(\alpha_i)$ is defined as a probability distribution for $\alpha_i \in (0, 1]$).
- **Mathematical note**: Existence and uniqueness of the variance-matched parameter
  $\bar{\alpha} \in (0, 1]$ hold for every $n \ge 1$, and the centered $(-1, 1]$ comparison holds
  across the regime $\alpha_i \in [3 / 4, 1]$ noted on lines 331–332. Across the unrestricted cube
  $(0, 1]^n$, however, the conjecture does not hold: for $n = 3$ and
  $\alpha = (1 / 2, 1 / 2, 1 / 3)$, the unique variance-matched parameter is $\bar{\alpha} = 4 / 9$
  (each side having total variance $14 / 3$), while
  $\mathcal{Q}_2(T_1(1 / 2) + T_2(1 / 2) + T_3(1 / 3)) \ge 1 / 3 = 243 / 729 > 241 / 729 =
  \mathcal{Q}_2(T_1(4 / 9) + T_2(4 / 9) + T_3(4 / 9))$.
- **Lean declarations**:
  - Conjecture statement and $n = 3$ counterexample:
    `Papers.arxiv_2201_09861.ExtremalVarianceConjecture`,
    `Papers.arxiv_2201_09861.one_third_le_levyConc_juskeviciusMeasure_pi_three`,
    `Papers.arxiv_2201_09861.levyConc_juskeviciusMeasure_pi_three_four_ninths`, and
    `Papers.arxiv_2201_09861.not_extremalVarianceConjecture`
    (`Papers/arxiv_2201_09861/VarianceConjecture.lean`).
  - Variance-matching uniqueness and positive $[3 / 4, 1]$ regime:
    `Papers.arxiv_2201_09861.existsUnique_matchingVarianceAlpha` and
    `Papers.arxiv_2201_09861.juskeviciusMeasure_pi_sum_Ioc_neg_one_one_le_of_mem_Icc_three_fourths_one`
    (`Papers/arxiv_2201_09861/VarianceConjecture.lean`).

*(Minor typographical note: in Lemma 4.1, , line 236 prints $f(m_1, \dots, m_n, k)$
for the bound $f(k_1, \dots, k_n, k)$ written explicitly in its proof on line 265, formalized as
`Papers.arxiv_2201_09861.card_le_middleDiagonalSum_of_isChainFree` in
`Papers/arxiv_2201_09861/UnitFractionBound.lean`.)*

## Source & Attribution

- **Title**: *The sharp form of the Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe*
- **Author(s)**: Tomas Juškevičius
- **Copyright**: Copyright © 2024 Tomas Juškevičius (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09861 (`arXiv:2201.09861`, `arXiv:2201.09861v1`); DOI: https://doi.org/10.1112/blms.13132; *Bulletin of the London Mathematical Society* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, sharpness statements, and
appendix reductions in `KolmRogArxiv.tex` (`arXiv:2201.09861v1`),
proved under standard Lean axioms inside `namespace Papers.arxiv_2201_09861`:

1. **Paul Lévy's Concentration Function & Uniform Quantile Discretization**
   (`PaperLib/Probability/Combinatorics/LevyConcentration.lean`):
   half-open `(x, x + h]`, open `(x, x + h)`, and closed `[x, x + h]` concentration functions
   (`ProbabilityTheory.levyConcMeasure`, `ProbabilityTheory.levyConcHalfOpen`), strict positivity,
   affine rescaling, uniform `m`-point quantile discretization (`ProbabilityTheory.discretizeLaw`),
   and the hybrid product-sum telescoping approximation of the Appendix (lines 347–389).
2. **Chain-Product LYM Inequality & Multiset `k`-Sperner Bounds**
   (`PaperLib/Order/Chain/LYM.lean`, `Papers/arxiv_2201_09861/UnitFractionBound.lean`):
   normalized matching, log-concavity/unimodality, Anderson's multiset LYM inequality
   (, `multisetBox_lym_inequality`), the `k`-Sperner slice-density inequality
   (`\eqref{sumaaa}`, `multisetBox_sum_div_le_of_isChainFree`), the middle-diagonal bound
   (, `card_le_middleDiagonalSum_of_isChainFree`), and `2`-separated product
   anti-concentration (`twoSeparated_uniformOfFinset_pi_sum_Ioc_le`).
3. **Arithmetic-Progression Laws `ν^k`, Extremal Mixtures `T(α)`, and Representation Lemma**
   (`Papers/arxiv_2201_09861/ArithProgMeasure.lean`, `ExtremalMeasure.lean`,
   `Representation.lean`):
   centered step-`2` uniform distributions `ν^k`, Juškevičius extremal mixtures
   `T(α) = (1 - τ) ν^(k + 1) + τ ν^k`, exact concentration `Q_2(T(α)) = α`, multi-parameter
   continuity in `(α_1, ..., α_n)`, strict variance monotonicity and bijection `(0, 1] → [0, ∞)`,
   and the Section 3 representation lemma (,
   `twoSeparatedFinset_repr_of_rational_levyConc` and `simple_rv_representation`).
4. **Sharp Kolmogorov–Rogozin / Leader–Radcliffe Inequality & Interval Variants**
   (`Papers/arxiv_2201_09861/MainInequality.lean`):
   unit-fraction simple random-variable bound (,
   `simple_rv_sum_Ioc_le_of_levyConc_eq_inv_nat`), the main sharp anti-concentration theorem
   (, `levyConc_sum_le_juskeviciusMeasure_pi` and
   `levyConc_sum_le_of_hasLaw_juskeviciusMeasure`), centered interval attainment on `(-ℓ, ℓ]`
   (`levyConc_sum_pi_juskeviciusMeasure`), saturation (`levyConc_sum_eq_of_hasLaw_juskeviciusMeasure`),
   and both open- and closed-interval variants (`levyConcOpen_sum_le_juskeviciusMeasure_pi`,
   `levyConcClosed_sum_le_juskeviciusMeasure_pi`).
5. **Local Limit Asymptotics, Kanter–Skellam Bounds, and Classical Kolmogorov–Rogozin**
   (`Papers/arxiv_2201_09861/ExtremalCharFun.lean`, `LocalLimitAsymptotics.lean`,
   `SkellamBounds.lean`, `KanterSkellam.lean`, `Corollaries.lean`):
   lattice local central limit theorems for non-reciprocal `T(α)` and half-step rescaled `ν^k`,
   Corollary 1.3 (, `exists_tendsto_zero_levyConc_sum_le_div_sqrt_variance` and
   `eventually_levyConc_sum_le_div_sqrt_variance`), Kanter's inequality
   (`kanter_abs_sum_sub_lt_one_le_skellam`), Mattner–Roos symmetric Skellam bounds, Corollary 1.4
   (, `levyConc_sum_le_skellam_and_sqrt_two_div_pi` and
   `levyConc_sum_le_poisson_sub_zero_one_and_sqrt`) with sharpness limits
   (`tendsto_levyConc_juskeviciusMeasure_one_sub_div_skellam`,
   `tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one`), and the scale-free Kolmogorov–Rogozin
   inequality (, `kolmogorov_rogozin_sqrt_two_div_pi` and
   `exists_pos_kolmogorov_rogozin`).
6. **Section 6 Variance-Matching Conjecture**
   (`Papers/arxiv_2201_09861/VarianceConjecture.lean`):
   statement (`ExtremalVarianceConjecture`), uniqueness of variance matching
   (`existsUnique_matchingVarianceAlpha`), proof of the centered `(-1, 1]` bound for
   `α_i ∈ [3 / 4, 1]` (`juskeviciusMeasure_pi_sum_Ioc_neg_one_one_le_of_mem_Icc_three_fourths_one`),
   and explicit refutation at `n = 3`, `α = (1 / 2, 1 / 2, 1 / 3)` versus `α_bar = 4 / 9`
   (`not_extremalVarianceConjecture`).

See `## Formalization Notes` for source statement notes and counterexamples.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2201_09861.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv_2201_09861/ArithProgMeasure.lean` | Centered step-`2` arithmetic-progression laws `ν^k` (`arithProgIntMeasure`, `arithProgMeasure`) |
| `Papers/arxiv_2201_09861/ExtremalMeasure.lean` | Juškevičius extremal mixtures `T(α)` (`juskeviciusMeasure`), continuity, variance bijection |
| `Papers/arxiv_2201_09861/UnitFractionBound.lean` | Multiset-box LYM, `k`-Sperner bound, `2`-separated product bound |
| `Papers/arxiv_2201_09861/SkellamBounds.lean` | Symmetric Skellam `{0, 1}` Fourier integral and Mattner–Roos `1 / √(π r)` bound |
| `Papers/arxiv_2201_09861/KanterSkellam.lean` | Symmetric trinomial laws, Skellam comparison, and Kanter's inequality |
| `Papers/arxiv_2201_09861/Representation.lean` | Exact `Q_2` evaluations and Section 3 `2`-separated mixture representation |
| `Papers/arxiv_2201_09861/ExtremalCharFun.lean` | Product sum variance, cosine characteristic functions, and Gaussian rescaled limits |
| `Papers/arxiv_2201_09861/LocalLimitAsymptotics.lean` | Lattice local CLT for `T(α)` and rescaled `ν^k`, and unified `(-ℓ, ℓ]` asymptotics |
| `Papers/arxiv_2201_09861/VarianceConjecture.lean` | Section 6 conjecture, `[3 / 4, 1]` centered bound, and `n = 3` refutation |
| `Papers/arxiv_2201_09861/MainInequality.lean` | Lemma 4.3, Theorem 1.2, centered attainment, open/closed variants |
| `Papers/arxiv_2201_09861/Corollaries.lean` | Corollary 1.3, Corollary 1.4, sharpness limits, Theorem 1.1 |
| `PaperLib/Order/Chain/LYM.lean` | Reusable chain-product normalized matching, LYM inequality, and `k`-Sperner cardinality bounds |
| `PaperLib/Probability/Combinatorics/LevyConcentration.lean` | Reusable Paul Lévy concentration function API and uniform CDF quantile discretization |
