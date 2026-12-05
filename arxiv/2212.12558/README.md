# Formalization of `arXiv:2212.12558`

Formalization in Lean 4 of Jean-Daniel Bancal and Pavel Sekatski (2022), *Simple Buehler-optimal
confidence intervals on the average success probability of independent Bernoulli trials*
(`arXiv:2212.12558`). All formalized definitions, sound theorems, repairs, and disproofs are
verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`): the non-independent sequential sampling claim in Section 6.1 (`main.tex:912-924`)
is refuted by `Papers.arxiv_2212_12558.sequential_dependent_counterexample` (and
`Papers.arxiv_2212_12558.exists_sequential_dependent_counterexample`), and the `d = n` endpoint of
Proposition 1 (Section 2, `main.tex:343-348`) is disproved and repaired on `0 ≤ d ≤ n - 1`
(`Papers.arxiv_2212_12558.prop_Inverse_d_eq_n_false`, `Papers.arxiv_2212_12558.bijOn_fBound`); see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Simple Buehler-optimal confidence intervals on the average success probability of independent Bernoulli trials*
- **Author(s)**: Jean-Daniel Bancal, Pavel Sekatski
- **Copyright**: Copyright © 2022 Jean-Daniel Bancal, Pavel Sekatski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12558v1 (`arXiv:2212.12558v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, benchmark properties, and
counterexamples are verified with zero `sorry`s under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external or domain-specific axioms.

Every compiled theorem, lemma, proposition, and corollary in `main.tex`
is formalized in `Papers.arxiv_2212_12558`, subject to two source findings logged in
[Formalization Notes](#formalization-notes):

1. **Repaired endpoint discrepancy** in Proposition 1 (Section 2,
   `main.tex:343-348`): the `d = n` endpoint is false (`prop_Inverse_d_eq_n_false`), and the
   repaired Proposition 1 is proved in full for `0 ≤ d ≤ n - 1` (`bijOn_fBound`, `fTilde_fBound_eq`,
   `fBound_fTilde_eq`).
2. **Refuted non-independent extension** in Section 6.1 (`main.tex:912-924`): see
   [Refuted Key Results](#refuted-key-results) below.

## Refuted Key Results

- Section 6.1 non-independent sequential sampling claim (`main.tex:912-924`, `arXiv:2212.12558`): the prose claim asserting that `\hat q^f_\alpha` and `\hat q^g_\alpha` yield valid `1 - \alpha` confidence bounds for the pathwise conditional average `\bar q = \frac{1}{n}\sum_i q_i` (`q_i = P(T_i = 1 \mid T_1 = t_1, \dots, T_{i-1} = t_{i-1})`) without trial independence is disproved under standard Lean axioms at `n = 3`, `\alpha = 1/4` by `Papers.arxiv_2212_12558.sequential_dependent_counterexample` and `Papers.arxiv_2212_12558.exists_sequential_dependent_counterexample` (coverage `147/200 < 3/4`; see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted Section 6.1 non-independent sequential claim): None (the independent sequential sampling claim at `main.tex:910` holds unconditionally and is proved in `Papers.arxiv_2212_12558.iIndepFun.qHatF_le_seqCondMean_prob` and `Papers.arxiv_2212_12558.iIndepFun.qHatG_le_seqCondMean_prob`, and all theorems, lemmas, and corollaries downstream of repaired Proposition 1 hold on `0 ≤ d ≤ n - 1`).

## Module Map

### Paper Modules (`Papers.arxiv_2212_12558`)

- [Papers/arxiv-2212.12558.lean](Papers/arxiv_2212_12558/): umbrella module re-exporting all seven
  paper modules.
- [Defs.lean](Papers/arxiv_2212_12558/Defs.lean): core functions `qElem` (`Q_n(c, p, s)`, Eq. 9), `qMax` (`Q_n(c, p)`,
  Eq. 10), `fBound` (`f_{\bar q}(d, n)`, Eq. 8), `alphaDag` (`\alpha^\dagger`, Eq. 16 & Eq. 18),
  `alphaStar` (`\alpha^*`, Eq. 6), `sElem` (`S_n(c, \alpha, s)`, Eq. 20), `sMax` (`S_n(c, \alpha)`,
  Eq. 19), `fTilde` (`\tilde f_\alpha`, Section 2), `qHatF` (`\hat q^f_\alpha`, Section 3),
  `gBound` (`g_{\bar q}`, Section 5), `gInv` (`g^{-1}_\alpha`, Section 5), `gTildeInv`
  (`\tilde g^{-1}_\alpha`, Section 5), `qHatG` (`\hat q^g_\alpha`, Eq. 5), `qHatZero`
  (`\hat q^0_\alpha`, Section 4), `qHatOne` (`\hat q^1_\alpha`, Section 4), and `qHatH`
  (`\hat q^H_\alpha`, Eq. 4).
- [InverseCdf.lean](Papers/arxiv_2212_12558/InverseCdf.lean): Section 2 — Hoeffding's Poisson–binomial lower-tail bound
  (Eq. 7) and achievability (Eq. 11), Lemma 1, Lemma 2 (and its two-sided inverse identities),
  repaired Proposition 1 (for `0 ≤ d ≤ n - 1`), and `prop_Inverse_d_eq_n_false`.
- [ConfidenceIntervals.lean](Papers/arxiv_2212_12558/ConfidenceIntervals.lean): Section 3 — Lemma 3 and Theorem 1 (lower and
  upper one-sided confidence intervals) for both `poissonBinomialMeasure` and
  `ProbabilityTheory.iIndepFun`.
- [LinearBounds.lean](Papers/arxiv_2212_12558/LinearBounds.lean): Section 5 — Lemma 5, Lemma 4 (linear upper bounds on
  `Q_n` and `S_n`) with `c = n - 1` tightness, and `\hat q^g_\alpha ≤ \hat q^f_\alpha` with exact
  agreement for `k ≤ 1` or `\alpha ≤ \alpha^*`.
- [AlphaDagQuarter.lean](Papers/arxiv_2212_12558/AlphaDagQuarter.lean): Section 5 — six-region proof under standard Lean
  axioms that `1/4 ≤ \alpha^\dagger(d, n)` (`1 ≤ d ≤ n - 1`) and `1/4 ≤ \alpha^*(k, n)`
  (`2 ≤ k ≤ n`), covering the four boundary rays via Topsøe logarithmic bounds, the finite table
  `6 ≤ n ≤ 15`, and the asymptotic interior `n ≥ 16`.
- [Optimality.lean](Papers/arxiv_2212_12558/Optimality.lean): Section 4 & Section 1 — monotonicity of `\hat q^f_\alpha` in
  `k`, Proposition 2 (lower and upper Buehler optimality), invalidity of Clopper–Pearson `\hat q^0`,
  large-`\alpha` invalidity of `\hat q^1`, and Hoeffding's 1963 bound `\hat q^H` (Eq. 4).
- [SimpleBound.lean](Papers/arxiv_2212_12558/SimpleBound.lean): Section 5 & Section 6 — Corollary 1 (lower and upper simple
  confidence intervals) including agreement for `\alpha ≤ 1/4`, Figure 1 quantitative properties,
  Section 6.1 independent sequential validity, and the Section 6.1 non-independent counterexample.

### Shared Library Foundations

- `PaperLib.Probability.Distributions.PoissonBinomialExtremal.PairPerturbation`: Hoeffding's (1956)
  two-coordinate variation identity and interior-constant minimizer existence theorem.
- `PaperLib.Probability.Distributions.PoissonBinomialExtremal.TwoPointMinimizer`: three-part
  binomial shifting identities and Hoeffding's two-point minimizer reduction.
- `PaperLib.Probability.Distributions.PoissonBinomialExtremal.HoeffdingBound`: Hoeffding's
  extremal Poisson–binomial lower-tail inequalities, exact achievability, and `n = 2` sharpness
  witnesses.
- Uses `TauCeti.Analysis.SpecialFunctions.IncompleteBeta`,
  `TauCeti.Probability.Distributions.{PoissonBinomial,Binomial,Bernoulli}`, and
  `PaperLib.Probability.Distributions.BinomialMedian`.

## Formalization Notes

Source: Jean-Daniel Bancal and Pavel Sekatski, *Simple Buehler-optimal confidence intervals on the
average success probability of independent Bernoulli trials*, `arXiv:2212.12558`
(`main.tex`).

### 1. Endpoint Domain of Proposition 1 (Section 2, `main.tex:343-348`)

The compiled statement of Proposition 1 (Section 2, `main.tex:343-348`,
`arXiv:2212.12558`) states:

> Let $n \in \mathbb{N}^*$ and $0 \le d \le n$. The function $f_{\bar q}(d, n)$ is bijective,
> strictly increasing on the domain $\bar q \in [0, \frac{d+1}{n}] \to \alpha \in [0, 1]$. Its
> inverse on this domain is given by $f^{-1}_\alpha(d, n) = \tilde f_\alpha(d, n)$.

At the endpoint $d = n$, for every $\bar q \in [0, 1]$ we have $n \bar q \le n = d$, so Eq. (8)
(`main.tex:213-218`) evaluates to
$$f_{\bar q}(n, n) = I_{\bar q}(n + 1, 0) = 0$$
identically on $[0, 1]$. Consequently, $\bar q \mapsto f_{\bar q}(n, n)$ is constant equal to $0$ on
$[0, 1]$, and is neither strictly increasing nor bijective onto $[0, 1]$ on $[0, (n + 1)/n]$.

- **Disproof in Lean**: `Papers.arxiv_2212_12558.prop_Inverse_d_eq_n_false` (in
  `Papers/arxiv_2212_12558/InverseCdf.lean`), proved under standard Lean axioms for all `n ≥ 1`.
- **Sharp repair**: Restricting to $0 \le d \le n - 1$ (matching Lemma 1 at
  `main.tex:238-239`, where $-1 \le d \le n - 1$, and Lemma 2 at
  `main.tex:281-282`, where $0 \le c \le n - 1$) restores strict monotonicity, bijectivity onto
  $[0, 1]$, and the two-sided inverse identities (`Papers.arxiv_2212_12558.bijOn_fBound`,
  `fTilde_fBound_eq`, `fBound_fTilde_eq`, `strictMonoOn_fTilde`, and `monotoneOn_fTilde`). All
  downstream confidence-interval results evaluate $f_{\bar q}(d, n)$ only at $d = n\bar T - 1$ for
  $1 \le n\bar T \le n$ (i.e. $0 \le d \le n - 1$) and therefore hold without change.

### 2. Non-Independent Sequential Sampling Extension (Section 6.1, `main.tex:912-924`)

Section 6.1 (`main.tex:909-924`, `arXiv:2212.12558`) first treats sequential sampling of
independent binary random variables (`main.tex:910`) and then considers arbitrarily correlated
sequential variables $T_1, \dots, T_n \in \{0, 1\}$ under a general joint distribution
$P(T_1, \dots, T_n)$ (`main.tex:912-924`). Defining pathwise conditional success probabilities
$$q_i = P(T_i = 1 \mid T_1 = t_1, \dots, T_{i-1} = t_{i-1}),$$
the text states (`main.tex:924`) that $\hat q^f_\alpha$ and $\hat q^g_\alpha$ can be used to bound
the pathwise average $\bar q = \frac{1}{n}\sum_{i=1}^n q_i$ during a single non-i.i.d. experiment.

Without independence between rounds, this bound does not hold in general. Take $n = 3$,
$\alpha = 1/4$, and the joint distribution on $\{0, 1\}^3$ supported on four realizations with
probabilities:

- $P(1, 0, 0) = 25/200$: $q_1 = 1/8$, $q_2 = 0$, $q_3 = 0$, so $\bar q = 1/24 < 1/12 = \hat q^f_{1/4}(1, 3) = \hat q^g_{1/4}(1, 3)$.
- $P(0, 1, 1) = 28/200$: $q_1 = 1/8$, $q_2 = 2/5$, $q_3 = 2/5$, so $\bar q = 37/120 < I^{-1}_{1/4}(2, 2) = \hat q^f_{1/4}(2, 3) = \hat q^g_{1/4}(2, 3)$ (since $I_{37/120}(2, 2) = 391534/1728000 < 1/4 < 7/27 = \alpha^*(2, 3)$).
- $P(0, 1, 0) = 42/200$: $q_1 = 1/8$, $q_2 = 2/5$, $q_3 = 2/5$, so $\bar q = 37/120 \ge 1/12$.
- $P(0, 0, 0) = 105/200$: $\bar q \ge 0 = \hat q^f_{1/4}(0, 3) = \hat q^g_{1/4}(0, 3)$.

Every realized prefix in the support has strictly positive probability across all three steps, yet
both $\hat q^f_{1/4}$ and $\hat q^g_{1/4}$ cover $\bar q$ with probability
$147/200 < 3/4 = 1 - \alpha$.

- **Disproof in Lean**: `Papers.arxiv_2212_12558.sequential_dependent_counterexample` and
  `Papers.arxiv_2212_12558.exists_sequential_dependent_counterexample` (in
  `Papers/arxiv_2212_12558/SimpleBound.lean`), proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Scope retained**: Under independence of the sequential trials (`ProbabilityTheory.iIndepFun`),
  the pathwise conditional mean `seqCondMean P X` agrees almost everywhere with the unconditional
  average `(∑ i, p i) / n`, and both $\hat q^f_\alpha$ and $\hat q^g_\alpha$ satisfy the
  $1 - \alpha$ confidence bound (`Papers.arxiv_2212_12558.iIndepFun.qHatF_le_seqCondMean_prob`
  and `Papers.arxiv_2212_12558.iIndepFun.qHatG_le_seqCondMean_prob`).
