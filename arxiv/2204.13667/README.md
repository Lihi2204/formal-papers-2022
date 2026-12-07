# On Weak Convergence of Quasi-Infinitely Divisible Laws (`arXiv:2204.13667v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. A. Khartov, *On weak convergence of quasi-infinitely divisible laws*
(`arXiv:2204.13667v1`), inside `namespace Papers.arxiv_2204_13667` and exported through
`Papers/arxiv_2204_13667.lean`.

## Formalization Notes

Formalization notes for A. A. Khartov, *On weak convergence of quasi-infinitely divisible laws*,
`arXiv:2204.13667v1` (`main.tex`). Both items below concern minor
typographical slips in displayed formulas of the preprint and are accompanied in
`namespace Papers.arxiv_2204_13667` by compiling counterexamples to the literal formulas together
with proofs of the intended statements under standard Lean axioms.

### 1. Section 2, Example 4 (`main.tex` line 208): Upper-Branch Value for $x > n$

- **Source text (`arXiv:2204.13667v1`, `main.tex` line 208)**:
  Defines $G_n(x) \colonequals 1 + \frac{x}{n}$ for $x \in [-n, n]$, $G_n(x) = 0$ for $x < -n$,
  and $G_n(x) = 1$ for $x > n$, and states: *"So $G_n$ are non-decreasing continuous functions,
  and $G_n(+\infty) = \|G_n\| = 2$, $n \in \mathbb{N}$."*
- **Discrepancy and counterexample**:
  At the right endpoint $x = n$, the linear branch takes the value $1 + \frac{n}{n} = 2$. Setting
  $G_n(x) = 1$ for $x > n$ (`Papers.arxiv_2204_13667.example4GLiteral`, indexed on $\mathbb{N}$
  via $n + 1$) introduces a downward jump from $2$ to $1$ at $x = n + 1$, so $G_n$ is neither
  monotone (`Papers.arxiv_2204_13667.not_monotone_example4GLiteral`) nor continuous
  (`Papers.arxiv_2204_13667.not_continuous_example4GLiteral`), and satisfies $G_n(+\infty) = 1$
  (`Papers.arxiv_2204_13667.limAtTop_example4GLiteral`) and $\|G_n\| = 3$
  (`Papers.arxiv_2204_13667.totalVariationReal_example4GLiteral`).
- **Formalized statement**:
  Setting the upper branch to $G_n(x) = 2$ for $x > n$ (`Papers.arxiv_2204_13667.example4G`)
  restores monotonicity (`monotone_example4G`), continuity (`continuous_example4G`),
  $G_n(+\infty) = 2$ (`limAtTop_example4G`), $\|G_n\| = 2$ (`totalVariationReal_example4G`),
  pointwise convergence $G_n(x) \to 1 \notin \mathbf{V}$, basic convergence $G_n \Rightarrow 0$
  (`convergesBasically_example4G`), failure of weak convergence (`not_weaklyConvergesBV_example4G`),
  and almost-everywhere convergence of the Fourier–Stieltjes transforms to $0$
  (`ae_tendsto_fourierStieltjes_example4G`).

### 2. Section 3, Theorem 4 (`main.tex` lines 304–311): Constant `1` vs. $\|G_n^-\|$ in Tightness Formula

- **Source text (`arXiv:2204.13667v1`, `main.tex` lines 307–310)**:
  In recalling the result of Lindner, Pan, and Sato (*Trans. Amer. Math. Soc.* 370 (2018),
  8483–8520, Theorem 4.3) for Hahn–Jordan negative parts $(G_n^-)_{n \in \mathbb{N}}$, line 308
  writes the tightness hypothesis as
  $$\lim_{r \to \infty} \sup_{n \in \mathbb{N}} \bigl(1 - |G_n^-|(r) + |G_n^-|(-r)\bigr) = 0,$$
  using the unit mass $1$ from the probability-distribution tail formula (Section 2, following
  equation (5), `main.tex` line 166) in place of the total variation $\|G_n^-\|$.
- **Discrepancy and counterexamples**:
  Because $G_n^-$ is non-decreasing in $\mathbf{V}$, $|G_n^-|(r) = G_n^-(r) \to \|G_n^-\|$ and
  $|G_n^-|(-r) \to 0$ as $r \to +\infty$, so $1 - |G_n^-|(r) + |G_n^-|(-r) \to 1 - \|G_n^-\|$ for
  each $n$:
  1. For the stationary (hence tight) quasi-infinitely divisible sequence
     $F_n = \mathrm{bernoulliCdf}(1/3)$, $\|G^-\| < 1$, so the literal expression fails to tend to
     $0$ whereas the true tail variation $\|G^-\| - |G^-|(r) + |G^-|(-r)$ tends to $0$
     (`Papers.arxiv_2204_13667.not_tendsto_literal_tightness_bernoulliCdf_third`).
  2. Conversely, calibrating a discrete Bernoulli convolution power with unit negative spectral
     variation $\|G_{\mathrm{disc}}^-\| = 1$ and alternating with oscillatory perturbed Cauchy
     quasi-infinitely divisible distributions whose negative spectral variation escapes to $+\infty$
     produces a sequence $(F_n)_{n \in \mathbb{N}}$ of quasi-infinitely divisible distribution
     functions converging weakly to a quasi-infinitely divisible distribution function $F$ such
     that $\sup_{n \in \mathbb{N}} \|G_n^-\| < \infty$ and
     $\lim_{r \to \infty} \sup_{n \in \mathbb{N}} (1 - |G_n^-|(r) + |G_n^-|(-r)) = 0$, yet
     $(G_n)_{n \in \mathbb{N}}$ does not converge weakly to $G$
     (`Papers.arxiv_2204_13667.exists_qid_counterexample_literal_theorem4`), giving a counterexample to the
     implication of Theorem 4 as literally printed on line 308.
- **Formalized statement**:
  Replacing the constant $1$ by $\|G_n^-\|$ (`totalVariationReal (hahnJordanNeg (G_seq n))`), so
  that tightness reads
  $$\lim_{r \to \infty} \sup_{n \in \mathbb{N}} \bigl(\|G_n^-\| - |G_n^-|(r) + |G_n^-|(-r)\bigr) = 0,$$
  yields the intended theorem
  (`Papers.arxiv_2204_13667.exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight`).

## Source & Attribution

- **Title**: *On weak convergence of quasi-infinitely divisible laws*
- **Author(s)**: A. A. Khartov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.13667 (`arXiv:2204.13667v1`); DOI: https://doi.org/10.2140/pjm.2023.322.341; Pacific J. Math. 322 (2023) 341-367
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries of `arXiv:2204.13667v1`
(Sections 1–4) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero
unproved conjecture hypotheses. Two minor typographical slips in displayed formulas of
`arXiv:2204.13667v1` (the upper branch of Example 4 on `main.tex` line 208 and the constant `1` in
place of $\|G_n^-\|$ in the tightness formula of Theorem 4 on `main.tex` line 308) are documented
with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Mathematical Content (`arXiv:2204.13667v1`) |
|:--- |:--- |
| `Papers/arxiv_2204_13667/Defs.lean` | Class $\mathbf{V}$ (`IsRightContBVZeroAtBot`), degenerate step CDFs $\mathds{1}_a$ (`stepCdf`), signed Lebesgue–Stieltjes measures (`signedStieltjesMeasure`), total and prefix variations (`totalVariationReal`, `prefixVariationReal`), monotone decompositions (`IsMonotoneBVDecomp`), and Hahn–Jordan cumulative components (`hahnJordanPos`, `hahnJordanNeg`). |
| `Papers/arxiv_2204_13667/StieltjesIntegral.lean` | Real and complex Lebesgue–Stieltjes integrals, Fubini swaps, Fourier–Stieltjes transforms (`fourierStieltjes`) and uniqueness in $\mathbf{V}$, weak convergence (`WeaklyConvergesBV`), basic convergence (`ConvergesBasically`) and limit uniqueness, relative compactness (`IsRelativelyCompactCdfSeq`), and `ProbabilityMeasure` bridges. |
| `Papers/arxiv_2204_13667/DistinguishedLog.lean` | Covering-map distinguished complex logarithm $\mathrm{Ln}\,f$ (`distinguishedLog`), compact-uniform convergence stability, characteristic functions of CDFs (`charFunCdf`), and compact-uniform convergence of characteristic functions under weak convergence. |
| `Papers/arxiv_2204_13667/LevyKernels.lean` | Nonnegative Lévy–Khinchine cosine kernel (`cosineLevyKernel`), quadratic upper bound, Laplace integral normalization, and Khinchine's averaged sinc kernel (`khinchineSincKernel`) with strict positive uniform bounds. |
| `Papers/arxiv_2204_13667/BasicConvergenceExamples.lean` | Equivalence of weak and basic convergence for CDFs and monotone functions in $\mathbf{V}$ (with `+∞` limit convergence), together with Section 2 Examples 1–4 (`example1G`, `example2G`, `example3G`, `example4GLiteral`, `example4G`). |
| `Papers/arxiv_2204_13667/FourierStieltjes.lean` | Helly's first and second theorems in $\mathbf{V}$, Banach–Steinhaus total-variation boundedness under weak convergence, Theorem 1 (`exists_bv_of_ae_tendsto_fourierStieltjes`), Proposition 1 (`proposition_fourierStieltjes_zero`), and Theorem 2 (`exists_bv_of_ae_tendsto_fourierStieltjes_of_neg_bdd`). |
| `Papers/arxiv_2204_13667/ZolotarevKernel.lean` | Lemma 1 (`stieltjesSetIntegral_zolotarevU`, `stieltjesSetIntegral_zolotarevV`, `stieltjesSetIntegral_zolotarevW`), Zolotarev exponent (`zolotarevExponent`), QID spectral pairs (`HasQIDSpectralPair`, `IsQuasiInfinitelyDivisibleCdf`), centering-scale invariance, spectral uniqueness, convolution powers, backward 1D Lévy–Khinchine realization, rational infinite divisibility, and non-ID Bernoulli QID witnesses (`bernoulliCdf`). |
| `Papers/arxiv_2204_13667/SpectralConvergence.lean` | Section 3–4 spectral convergence under bounded total variation: Theorem 3 (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_weaklyConvergesBV_spectral`), Theorem 5 (`exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd`), Theorem 7 (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact`), Corollary 3 (`weaklyConvergesBV_of_isRelativelyCompact_of_totalVariation_bdd`), and Theorem 8 (`weaklyConvergesBV_iff_of_totalVariation_bdd`). |
| `Papers/arxiv_2204_13667/KhinchineFunctional.lean` | Khinchine's functional $\chi_\delta(f)$ (`khinchineFunctional`), sinc-kernel representation, negative-variation total-variation bounds, nonvanishing of infinitely divisible characteristic functions, and compound-Poisson monotone QID approximations. |
| `Papers/arxiv_2204_13667/NegativeVariationCriteria.lean` | Theorem 6 (`exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd`), amended Theorem 4 (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight`), two-way 1D Lévy–Khinchine–Zolotarev equivalence (`isInfinitelyDivisibleCdf_iff_exists_monotone_spectral`), Corollaries 1, 2, 4, Theorems 9, 10, and non-stationary non-ID Bernoulli QID joint non-vacuity checks. |
| `Papers/arxiv_2204_13667/TightnessCounterexample.lean` | Non-closure of `IsQuasiInfinitelyDivisibleCdf` under weak convergence (`exists_weak_limit_qid_not_qid`), Cauchy QID spectral representation (`hasQIDSpectralPair_cauchyCdf`), stationary discrepancy on `bernoulliCdf (1 / 3)`, and genuine QID counterexample to the literal line-308 formula in Theorem 4 (`exists_qid_counterexample_literal_theorem4`). |
