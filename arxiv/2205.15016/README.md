# Formalization of *A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning* (`arXiv:2205.15016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning*
- **Author(s)**: Amir Saki, Usef Faghihi
- **Copyright**: Copyright © 2022 Amir Saki, Usef Faghihi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15016 (`arXiv:2205.15016v1`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the mathematical definitions, examples, lemmas, propositions, theorems,
and corollaries in `arXiv:2205.15016v1` (Sections 3–11 and Appendix D), proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms. All declarations in `Papers/arxiv-2205.15016/` are isolated inside
`namespace Papers.arxiv_2205_15016` and built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` measure-theoretic probability, triangular-norm, fuzzy-set, and causal-inference
carriers.

Seven statement discrepancies in `arXiv:2205.15016v1` (four in Section 7, two in Section 8, and
one in Section 9) are formally witnessed by counterexamples on genuine probability spaces and
paired with sharp repaired theorems; see [Formalization Notes](#formalization-notes) for exact citations and
declarations. In Section 9's 10,000-unit Monte Carlo simulation example, the exact population
fuzzy attributes (`low`, `medium`, `high` on $\{0, \dots, 9\}$), FATE algebra, ignorability
identification theorem, and sequential three-level assignment are formalized symbolically and
instantiated on a concrete 810-point joint probability space; the external Python Monte Carlo
dataset referenced via GitHub is not hardcoded.

## Reusable Library Addition

- `PaperLib.Order.Lattice.ParametricTriangularNorm`
  (`PaperLib/Order/Lattice/ParametricTriangularNorm.lean`): Hamacher product $T_{\mathrm{H}_0}$,
  Sugeno–Weber parametric t-norm family $T_p^{\mathrm{SW}}$ on $(-1, \infty)$ and $[-1, \infty]$,
  Aczél–Alsina parametric t-norm family $T_p^{\mathrm{AA}}$ on $(0, \infty)$ and $[0, \infty]$,
  dominance/monotonicity chains, and finite iterated t-norm conjunctions `TNorm.prodList`.

## Section-to-Module Map

- **`Papers/arxiv-2205.15016.lean`**: Top-level umbrella re-exporting all ten paper modules.
- **`Papers/arxiv-2205.15016/Foundations.lean`** (Sections 3–6):
  Kolmogorov probability axioms and complement rules; fuzzy attributes on `unitInterval` and order
  isomorphism with `FuzzySet.LFuzzySet`; $t$-norm conjunction and piecewise-linear attributes on
  $[0, 10]$; classic binary ATE identification via `ProbabilityTheory.avgTreatmentEffect`; Diamond
  Property (commutativity, identity, and associativity on realized probabilities), Golden Property,
  and the `Bernoulli(3/5)` / `Bernoulli(7/10)` impossibility and row-normalization counterexamples
  for $T_{\mathrm{G}} = \min$.
- **`Papers/arxiv-2205.15016/DiscretePFL.lean`** (Section 7: core, Lemma 7.1, Bullets 1–4):
  Experiment ($\star$) (`omegaIsA`, `xiElem`, `xiRV`), canonical finite probability-space
  construction (`exists_canonical_experiment_star`), total probability and expectation laws,
  shifted-expectation Lemma 7.1 (finite and countable support), and conditional
  laws/expectations for Bullets 1–4.
- **`Papers/arxiv-2205.15016/DiscreteConditional.lean`** (Section 7: Bullets 5–8 & counterexamples):
  Conditional laws and expectations for $Y \mid \xi_{X,A}$, $X \mid \xi_{X,A}$,
  $\xi_{Y,B} \mid \xi_{x,A}$, $\xi_{y,B} \mid \xi_{X,A}$, and $\xi_{Y,B} \mid \xi_{X,A}$
  (including `condProb_xiRV_given_xiRV_of_ne_base_eq_mul`), together with the eight finite
  probability-space counterexamples witnessing Section 7 discrepancies.
- **`Papers/arxiv-2205.15016/Models.lean`** (Sections 8–8.3):
  Standard $t$-norm models (`stdCondProb`, `stdCondProbNot`, `stdMultiCondProb`, `stdJointMeasure`,
  Golden Property characterization and counterexamples for $T_{\mathrm{G}}$ and $T_{\mathrm{L}}$);
  Classic Model and the complement-sum characterization ($\lvert\Omega\rvert = 2$ and crisp
  singleton); Classic Probability Based Model (standard and non-standard Bayes rule); and Simple
  Fuzzy Model with the species reproductive-capability example (exact rational calculations and
  concrete Experiment ($\star$) realizations).
- **`Papers/arxiv-2205.15016/ExtendedModels.lean`** (Sections 8.4–8.8):
  Relative Fuzzy Model (equality with Simple Fuzzy Model under $T_{\mathrm{G}}$ when
  $\|x_0\| = \|y_0\| > 0$ and counterexample otherwise); Membership Degree Scaled Model;
  Generalized Membership Degree Based Models; Generalized Standard Models; and Random Generalized
  Standard Models.
- **`Papers/arxiv-2205.15016/CausalFATE.lean`** (Section 9):
  Fuzzy potential outcomes $Y(A)$, Fuzzy Average Treatment Effects ($\mathrm{FATE}_l^h$,
  $\mathrm{FATE}_l^m$, $\mathrm{FATE}_m^h$), additivity, reduction to binary ATE, fuzzy ignorability,
  the 8-step Bernoulli identification chain, general Bochner-integrable identification, and
  sequential three-level assignment (including the boundary remainder identity and counterexample
  on $S \setminus \{t_{high}\}$).
- **`Papers/arxiv-2205.15016/LinguisticFATE.lean`** (Section 9, Example 9.1):
  Piecewise-linear attributes `fateLow9`, `fateMedium9`, `fateHigh9` on `{0, ..., 9}` and `[0, 9]`,
  Ruspini partition property, and concrete 810-point joint probability-space realization
  (`exists_fate_joint_witness`).
- **`Papers/arxiv-2205.15016/MeasurePFL.lean`** (Appendix D & Section 10 general core):
  Heaviside step function and Dirac calculus (`heaviside`, `cdf_dirac_eq_heaviside`,
  `mixedRefMeasure`, `countableMixedRefMeasure`, `map_eq_sum_dirac_of_mem_finset`); canonical
  `Measure.compProd` Experiment ($\star$) realization (`contExpKernel`, `contExpMeasure`, `contXi`);
  Appendix C.6 disintegration bridge (`experimentFiberProb_eq_probReal_xiElem`,
  `experimentStar_law_of_cond_eq`), piecewise law, Dirac-mixture decompositions, and general
  expectation theorem (Theorem 10.1).
- **`Papers/arxiv-2205.15016/ContinuousPFL.lean`** (Section 10 continuous/conditional & Example 10.6):
  Generalized PDF `genPdfXi` against `volume + Measure.dirac xA`, absolute continuity, CDF via
  `heaviside`, derivative away from `xA` (Theorem 10.2, `theoremCont_of_continuous`,
  `contExpMeasure_genPdfXi`, `hasDerivAt_cdf_map_contXi_of_ne_base`); conditional generalized PDFs
  and conditional CDFs (Theorem 10.3, `cdf_map_xi_cond_eq_integral_add_heaviside`,
  `hasDerivAt_cdf_map_xi_cond_of_ne_base`) and Corollaries 10.4–10.5 (`map_xi_cond_genPdf_of_indep`,
  `condDensityGivenNotB`, `map_X_cond_xi_base_eq_withDensity`,
  `map_xi_cond_xi_base_eq_withDensity`, `map_xi_cond_xi_base_of_cond_law`); and rainfall and
  collected-water reductions and continuous regular-conditional-law limit (`example10_6_genPdf_wet`,
  `example10_6_expectation_wet`, `example10_6_cond_genPdf_wet_given_X`,
  `example10_6_cond_law_Y_given_xiHigh`, `example10_6_cond_pdf_Y_given_xiHigh`,
  `example10_6_cond_law_Y_given_xiHigh_of_indep`,
  `example10_6_cond_pdf_Y_given_xiHigh_of_indep`, `example10_6_cont_cond_limit`).
- **`Papers/arxiv-2205.15016/ZadehComparison.lean`** (Section 11 & concrete continuous realizations):
  Exact comparison with Zadeh's probability and mean (`zadehProb`, `zadehMean`), concrete
  `Uniform(0, 10)` realization (`exists_continuous_experiment_star_witness`), and two-attribute
  Markov-kernel realization (`exists_two_attribute_cond_xi_witness`).

## Formalization Notes

All entries below refer strictly to the compiled source of
`A_FUNDAMENTAL_PROBABILISTIC_FUZZY_LOGIC_FRAMEWORK_SUITABLE_FOR_CAUSAL_REASONING.tex` in
`arXiv:2205.15016v1` (Amir Saki and Usef Faghihi, *A Fundamental Probabilistic Fuzzy Logic
Framework Suitable for Causal Reasoning*). Every item is paired with a compiling Lean 4
counterexample on genuine probability spaces satisfying the standing assumptions of the paper,
together with the repaired theorem proved under standard Lean axioms.

### 1. Base-point convention for $\xi_{x_A, A}$ (Section 7, line 504)

- **Source (`arXiv:2205.15016v1`, Section 7, line 504)**: States the convention
  that $\xi_{x_A, A}$ is the constant random variable equal to $1$, while line 505 writes
  $\mathbb{E}(\xi_{x,A}) = x_A + (x - x_A)\mathbb{P}(x \text{ is } A)$ for all $x \in \Omega$,
  and lines 518–519 and 1204/1211 use $\mathbb{P}(\xi_{x_A, A} = x_A) = 1 - \mathbb{P}(x_A \text{ is } A) = 1$.
- **Discrepancy**: Whenever $x_A \neq 1$ (for instance $x_A = 0$, as used in Section 10 and
  Section 11), the constant-$1$ variable violates both $\mathbb{P}(\xi_{x_A, A} = x_A) = 1$ and
  $\mathbb{E}(\xi_{x_A, A}) = x_A$.
- **Counterexample**: `Papers.arxiv_2205_15016.counterexample_xiElem_base_const_one` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean` (uniform space on `Bool × Bool`, $x_A = 0$,
  $\mathbb{P}(E_0) = 0$).
- **Repaired statement**: Defining $\xi_{x_A, A} \equiv x_A$ (uniformly via `xiElem x xA (E x)`)
  satisfies $\mathbb{P}(\xi_{x_A, A} = x_A) = 1$ and $\mathbb{E}(\xi_{x_A, A}) = x_A$ for every
  real base point $x_A$; see `xiElem_preimage_base_self`, `prob_xiElem_base_eq_base`,
  `integral_xiElem_base`, and `integral_xiElem` in `Papers/arxiv-2205.15016/DiscretePFL.lean`.

### 2. Missing $\mathbb{P}(y \text{ is } B)$ factor in Bullet 2 (Section 7, lines 561 & 568)

- **Source (`arXiv:2205.15016v1`, Section 7, Bullet 2, lines 561 and 568)**:
  Writes
  $$\mathbb{P}(X = \alpha \mid \neg(y \text{ is } B)) = \frac{\mathbb{P}(X = \alpha) - \mathbb{P}(X = \alpha \mid y \text{ is } B)}{1 - \mathbb{P}(y \text{ is } B)}$$
  and
  $$\mathbb{E}(X \mid \xi_{y,B} = y_B) = \frac{\mathbb{E}(X) - \mathbb{E}(X \mid y \text{ is } B)}{1 - \mathbb{P}(y \text{ is } B)}.$$
- **Discrepancy**: From Bayes' rule in lines 559–560,
  $\mathbb{P}(y \text{ is } B \mid X = \alpha)\mathbb{P}(X = \alpha) = \mathbb{P}(X = \alpha \mid y \text{ is } B)\mathbb{P}(y \text{ is } B)$,
  so the factor $\mathbb{P}(y \text{ is } B)$ was dropped from the second term of both numerators.
  When $X$ and $(y \text{ is } B)$ are independent with $\mathbb{P}(X = 1) = \mathbb{P}(y \text{ is } B) = 1/2$,
  the unscaled formulas evaluate to $0$ instead of $1/2$.
- **Counterexamples**: `Papers.arxiv_2205_15016.counterexample_bullet2_unscaled_bayes` and
  `Papers.arxiv_2205_15016.counterexample_bullet2_unscaled_condExp` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean`.
- **Repaired statements**: `condProb_X_given_not_event` and `condExp_X_given_xiElem_base` in
  `Papers/arxiv-2205.15016/DiscretePFL.lean`, restoring the factor $\mathbb{P}(y \text{ is } B)$
  in both numerators.

### 3. Extra $\beta$ factor and $\alpha = x_A$ conditioning event in Bullet 7 (Section 7, lines 704, 710–711, 719, 725–726)

- **Source (`arXiv:2205.15016v1`, Section 7, Bullet 7, lines 704, 710–711, 719, 725–726)**:
  Writes $(\beta - y_B)\beta$ inside the sum for $\mathbb{E}(\xi_{Y,B} \mid \xi_{x,A} = \alpha)$
  both in the general case (lines 710–711) and under conditional independence (lines 725–726), and
  writes $\neg(\alpha \text{ is } A)$ in the $\alpha = x_A$ branch (lines 704, 711, 719, 726).
- **Discrepancy**: By Lemma 7.1 (line 530), the summand weight is $(\beta - y_B)$, not
  $(\beta - y_B)\beta$. When $Y \in \{0, 2\}$ with $y_B = 0$ and $\mathbb{P}(\xi_{Y,B} = 2 \mid \xi_{1,A} = 1) = 1/2$,
  the quadratic summand evaluates to $2$ instead of the true expectation $1$. Moreover, when
  $x \neq x_A$ and $\alpha = x_A$, the conditioning event $\{\xi_{x,A} = x_A\}$ is
  $\neg(x \text{ is } A)$ rather than $\neg(\alpha \text{ is } A) = \neg(x_A \text{ is } A)$
  (which has probability $1$).
- **Counterexamples**: `Papers.arxiv_2205_15016.counterexample_bullet7_quadratic_condExp`,
  `Papers.arxiv_2205_15016.counterexample_bullet7_indep_quadratic_condExp`, and
  `Papers.arxiv_2205_15016.counterexample_bullet7_alpha_base_event` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean`.
- **Repaired statements**: `condProb_xiRV_given_xiElem_of_ne_base`, `condExp_xiRV_given_xiElem`,
  `condProb_xiRV_given_xiElem_of_indep`, and `condExp_xiRV_given_xiElem_of_indep` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean` with linear factor $(\beta - y_B)$ and
  conditioning event $\neg(x \text{ is } A)$ at $\alpha = x_A$.

### 4. Unconditioned $\mathbb{P}(Y = y)$ in Bullet 8b total probability expansion (Section 7, lines 764–798)

- **Source (`arXiv:2205.15016v1`, Section 7, Bullet 8b, lines 764–768, 782–783, 793, 798)**:
  Expands $\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{X,A} = \alpha)$ using the unconditioned weight
  $\mathbb{P}(Y = y)$ instead of $\mathbb{P}(Y = y \mid \xi_{X,A} = \alpha)$. This yields
  $\mathbb{P}(\xi_{\beta,B} = \beta \mid Y = \beta, \xi_{X,A} = \alpha)\,\mathbb{P}(Y = \beta)$
  (line 768),
  $\mathbb{P}(\beta \text{ is } B \mid (\alpha \text{ is } A) \land (X = \alpha) \land (Y = \beta))\,\mathbb{P}(Y = \beta)$
  for $\alpha \neq x_A$ (lines 782, 793), and denominator $1 - \mathbb{P}(\Omega \text{ is } A \mid Y = \beta)$
  for $\alpha = x_A$ (lines 783, 798).
- **Discrepancy**: In the law of total probability conditioned on $\xi_{X,A} = \alpha$, the mixing
  weights are $\mathbb{P}(Y = y \mid \xi_{X,A} = \alpha)$. When $X$ and $Y$ are correlated (for
  example $Y = 2 X$ on `(Bool × Bool, ceMeasure)`), the unconditioned factor yields $1/2$ instead
  of $1$ for $\alpha = 1 \neq 0$, and the denominator $1 - \mathbb{P}(\Omega \text{ is } A \mid Y = 2)$
  yields $1/2$ instead of $1/3$ for $\alpha = 0 = x_A$.
- **Counterexamples**: `Papers.arxiv_2205_15016.counterexample_bullet8_unconditioned_Y_ne_base`
  and `Papers.arxiv_2205_15016.counterexample_bullet8_unconditioned_Y_base` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean`.
- **Repaired statements**: `condProb_xiRV_given_xiRV_eq_sum`,
  `condProb_xiRV_given_xiRV_of_ne_base_eq_mul`, `condProb_xiRV_given_xiRV_of_ne_base`,
  `condExp_xiRV_given_xiRV_of_ne_base`, and `condExp_xiRV_given_xiRV_base` in
  `Papers/arxiv-2205.15016/DiscreteConditional.lean` (using $\mathbb{P}(Y = \beta \mid (\alpha \text{ is } A) \land (X = \alpha))$
  for $\alpha \neq x_A$ and denominator $1 - \mathbb{P}(\Omega \text{ is } A)$ for $\alpha = x_A$).
  (Minor index-label typos in Section 7—writing $y_A$ for $y_B$ on lines 613–614 and 757, and
  $\beta$ for $y$ inside $\sum_{y \in \Omega'}$ on lines 792–793 and 797—are also corrected in the
  corresponding Lean statements.)

### 5. Golden Property at $\alpha = x_A$ in Standard Models (Section 8, line 823)

- **Source (`arXiv:2205.15016v1`, Section 8, line 823)**: States that in every Standard Model
  (for an arbitrary $t$-norm $T$), the conditional distribution of $\xi_{y,B}$ given
  $\xi_{x,A} = \alpha$ satisfies the Golden Property with respect to $\xi_{y,B} = y_B$.
- **Discrepancy**: On the four-cell joint distribution of $(\xi_{x,A}, \xi_{y,B})$ (which is
  nonnegative iff $T_{\mathrm{L}}(a, b) \le T(a, b)$), the Golden Property holds unconditionally
  when $\alpha = x$, whereas when $\alpha = x_A$ (and $a = \mathbb{P}(x \text{ is } A) < 1$) it
  holds if and only if $T(b, 1 - a) = b - T(a, b)$. This identity holds for the product $t$-norm
  $T_{\mathrm{P}}$ but fails for the Gödel minimum $t$-norm $T_{\mathrm{G}}$ (e.g. $a = 1/2$,
  $b = 2/5$) and for the Łukasiewicz $t$-norm $T_{\mathrm{L}}$ (e.g. $a = b = 1/2$).
- **Counterexamples**: `Papers.arxiv_2205_15016.counterexample_stdModel_golden_godel` and
  `Papers.arxiv_2205_15016.counterexample_stdModel_golden_lukasiewicz` in
  `Papers/arxiv-2205.15016/Models.lean`.
- **Repaired statements**: `stdJointMeasure_satisfiesGoldenProperty_at_nonbase`,
  `stdJointMeasure_satisfiesGoldenProperty_at_base_iff`, and
  `stdJointMeasure_product_satisfiesGoldenProperty` in `Papers/arxiv-2205.15016/Models.lean`.

### 6. Relative Fuzzy Model vs. Simple Fuzzy Model under $T_{\mathrm{G}} = \min$ (Section 8.4, line 1042)

- **Source (`arXiv:2205.15016v1`, Section 8.4, line 1042)**: States that the
  Relative Fuzzy Model conditional probability
  $\mathbb{P}(y_0 \text{ is } B \mid x_0 \text{ is } A) = T(\mu_B(y_0)/\|y_0\|, \mu_A(x_0)/\|x_0\|) / (\mu_A(x_0)/\|x_0\|)$
  coincides with the Simple Fuzzy Model formula $\min(\mu_B(y_0), \mu_A(x_0)) / \mu_A(x_0)$ when
  $T = \min$.
- **Discrepancy**: Factoring out the normalization constants cancels cleanly whenever
  $\|x_0\| = \|y_0\| > 0$ (in particular when $x_0 = y_0$ or under a Ruspini partition
  $\|x\| \equiv 1$), but fails when $\|x_0\| \neq \|y_0\|$.
- **Counterexample**: `Papers.arxiv_2205_15016.counterexample_rfm_godel_ne_simple` in
  `Papers/arxiv-2205.15016/ExtendedModels.lean` (giving $1/2 \neq 1$ for $x_0 = 0, y_0 = 1$ with
  $\|0\| = 1/2$ and $\|1\| = 1$).
- **Repaired statement**: `relFuzzyCondProb_godel_eq_simpleFuzzyCondProb` in
  `Papers/arxiv-2205.15016/ExtendedModels.lean`, proving equality under $\|x_0\| = \|y_0\| > 0$.

### 7. Three-level partition sum on $\mathrm{Supp}(T) \setminus \{t_{high}\}$ (Section 9, lines 1110–1112)

- **Source (`arXiv:2205.15016v1`, Section 9, lines 1110–1112)**: States that if
  $\mathbb{P}(t \text{ is } low) + \mathbb{P}(t \text{ is } medium) + \mathbb{P}(t \text{ is } high) = 1$
  holds for every $t \in \mathrm{Supp}(T) \setminus \{t_{high}\}$, then
  $\mathbb{P}(T \text{ is } low) + \mathbb{P}(T \text{ is } medium) + \mathbb{P}(T \text{ is } high) = 1$.
- **Discrepancy**: Because $\mathbb{P}(t_{high} \text{ is } high) = 0$ at the base point $t_{high}$,
  expanding by total probability over $\mathrm{Supp}(T)$ leaves the boundary term
  $(\mathbb{P}(t_{high} \text{ is } low) + \mathbb{P}(t_{high} \text{ is } medium) - 1)\,\mathbb{P}(T = t_{high})$.
  When $\mathbb{P}(T = t_{high}) > 0$ and $\mathbb{P}(t_{high} \text{ is } low) + \mathbb{P}(t_{high} \text{ is } medium) \neq 1$,
  the total sum differs from $1$.
- **Counterexample**: `Papers.arxiv_2205_15016.counterexample_three_sum_erase_without_boundary` in
  `Papers/arxiv-2205.15016/CausalFATE.lean` (uniform treatment on $\{0, 1\}$ with $t_{high} = 1$,
  yielding total probability $3/4 \neq 1$).
- **Repaired statements**: `prob_omegaIsA_three_sum_eq_one` (under partition of unity on all of $S$),
  `prob_omegaIsA_three_sum_eq_one_add` (exact boundary-remainder identity), and
  `prob_omegaIsA_three_sum_eq_one_of_erase` (under $\mathbb{P}(T = t_{high}) = 0$ or
  $\mathbb{P}(t_{high} \text{ is } low) + \mathbb{P}(t_{high} \text{ is } medium) = 1$) in
  `Papers/arxiv-2205.15016/CausalFATE.lean`.
