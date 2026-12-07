# Moment Generating Stirling Numbers and Applications (`arXiv:2206.08837`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ludwig Frank, *Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies appear in the compiled LaTeX source (`main.tex`) of Ludwig Frank, *Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837v1`). Each item below gives the exact source location, a brief mathematical explanation, the amended statement formalized in Lean 4, and (for every non-typographical discrepancy) a compiling Lean 4 counterexample on genuine carriers satisfying all standing assumptions of the paper.

### 1. Exponential generating function $E_k(x, z)$ (`main.tex`, Section 2.2, Theorem 2.20d, Eq. (2.55), line 459)

- **Source statement**: For integer $k$,
  $$E_k(x, z) = \sum_{i \ge 0, j \ge 0} b_{i,j,k} \frac{x^i}{i!} \frac{z^j}{j!} = e^{k \cdot z} \cdot \exp((e^x - 1) \cdot z).$$
- **Note**: Expanding $\sum_{j \ge 0} \left(\sum_{i \ge 0} b_{i,j,k} \frac{x^i}{i!}\right) \frac{z^j}{j!}$ via Eq. (2.53) yields $\sum_{j \ge 0} (e^x - 1)^j e^{k \cdot x} \frac{z^j}{j!} = e^{k \cdot x} \cdot \exp((e^x - 1) \cdot z)$; the exponent in the first factor has $x$ rather than $z$.
- **Counterexample**: `Papers.arxiv_2206_08837.erratum_generating_a42_counterexample` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`) shows that at $k = 1 \in \mathbb{Z}$, $x = 1$, and $z = 2$, the double series is unconditionally summable on $\mathbb{N} \times \mathbb{N}$ and equals $e^{1 + 2(e - 1)} \neq e^{2 + 2(e - 1)}$.
- **Amended formalization**: `hasSum_prod_momentStirlingSecond_second_div_factorial`, `tsum_prod_momentStirlingSecond_second_div_factorial`, and `hasSum_prod_momentStirlingSecond_int_second_div_factorial` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`), with right-hand side $e^{k \cdot x} \cdot \exp((e^x - 1) \cdot z)$.

### 2. Binomial generating function $B_{i,k}(x)$ (`main.tex`, Section 2.2, Theorem 2.20e, Eq. (2.56), line 463)

- **Source statement**:
  $$B_{i,k}(x) = \sum_{j \ge 0} b_{i,j,k} \binom{x}{j} = x^i \cdot (k + 1)^i.$$
- **Note**: Since $b_{i,j,k} = 0$ for $j > i$, the polynomial identity Eq. (2.28) (Theorem 2.7) gives $\sum_{j=0}^{i} b_{i,j,k} \binom{x}{j} = (x + k)^i$ rather than $x^i (k + 1)^i$.
- **Counterexample**: `Papers.arxiv_2206_08837.erratum_generating_a43_counterexample` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`) evaluates at $i = 1$, $k = 1$, and $x = 2$, obtaining $\sum_{j=0}^{\infty} b_{1,j,1} \binom{2}{j} = 3 \neq 2^1 (1 + 1)^1 = 4$.
- **Amended formalization**: `hasSum_momentStirlingSecond_mul_ringChoose` and `tsum_momentStirlingSecond_mul_ringChoose` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`), with right-hand side $(x + k)^i$.

### 3. Mixed exponential-binomial generating function $EB_k(x, y)$ (`main.tex`, Section 2.2, Theorem 2.20f, Eq. (2.57), line 467)

- **Source statement**:
  $$EB_k(x, y) = \sum_{i \ge 0, j \ge 0} b_{i,j,k} \frac{y^i}{i!} \binom{x}{j} = e^{(k + 1) \cdot x \cdot y}.$$
- **Note**: Summing $B_{i,k}(x) \frac{y^i}{i!} = (x + k)^i \frac{y^i}{i!}$ over $i \ge 0$ yields $e^{(x + k) \cdot y}$ rather than $e^{(k + 1) \cdot x \cdot y}$ (propagating the $(x + k)^i$ vs. $x^i (k + 1)^i$ discrepancy from Eq. (2.56)).
- **Counterexample**: `Papers.arxiv_2206_08837.erratum_generating_a44_counterexample` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`) shows that at $k = 1$, $x = 2$, and $y = 1$, the double series is unconditionally summable on $\mathbb{N} \times \mathbb{N}$ and both the joint sum and iterated sum equal $e^{(2 + 1) \cdot 1} = e^3 \neq e^{(1 + 1) \cdot 2 \cdot 1} = e^4$.
- **Amended formalization**: `hasSum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose`, `hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose`, and `hasSum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one` (`Papers/arxiv_2206_08837/GeneratingFunctions.lean`), with right-hand side $e^{(x + k) \cdot y}$.

### 4. Summation index typo in discrete uniform moment formula (`main.tex`, Section 3, Eq. (3.31), line 901)

- **Source statement**:
  $$M_m(X_N) = \frac{1}{N} \cdot \sum_{j=0}^{m} b_{m,j,0} \cdot \binom{N}{r + 1}.$$
- **Note**: The binomial coefficient writes $\binom{N}{r + 1}$ with an unbound index $r$ instead of the summation variable $j$ (cf. Theorem 3.8e, Eq. (3.36), on line 919, which uses $\binom{N}{j + 1}$).
- **Amended formalization**: `discreteUniformMoment` (`Papers/arxiv_2206_08837/CentralMoments.lean`), using $\binom{N}{j + 1}$.

### 5. Mean and central moment of the shifted discrete phase-type distribution (`main.tex`, Section 3, Theorem 3.8f, Eq. (3.37), lines 920--927)

- **Source statement**: For $X_{\mathbf{a},\mathbf{A}} \sim PH_D(\mathbf{a}, \mathbf{A})$ on $\{0, 1, 2, \dots\}$ with $P(X_{\mathbf{a},\mathbf{A}} = 0) = 1 - \mathbf{a}\mathbf{e}$ and $P(X_{\mathbf{a},\mathbf{A}} = n) = \mathbf{a}\mathbf{A}^{n-1}(\mathbf{I} - \mathbf{A})\mathbf{e}$ for $n \ge 1$, Theorem 3.8f writes
  $$C_m(X_{\mathbf{a},\mathbf{A}}) = (1 - \mathbf{a}\mathbf{e})(1 - M_1(X_{\mathbf{a},\mathbf{A}}))^m + \mathbf{a}\sum_{j=0}^m b_{m,j,2 - M_1(X_{\mathbf{a},\mathbf{A}})} \mathbf{A}^j (\mathbf{I} - \mathbf{A})^{-j}\mathbf{e}$$
  with $M_1(X_{\mathbf{a},\mathbf{A}}) = 1 + \mathbf{a} \cdot (\mathbf{I} - \mathbf{A})^{-1} \cdot \mathbf{e}_{\dim(\mathbf{A})}$.
- **Note**: Because $X_{\mathbf{a},\mathbf{A}}$ takes values in $\{0, 1, 2, \dots\}$ (shifted by $-1$ relative to $\overline{\mathcal{R}}_1$, as defined on lines 557--558 and 920), its true mean is $M_1(X_{\mathbf{a},\mathbf{A}}) = \sum_{n=1}^{\infty} n\,\mathbf{a}\mathbf{A}^{n-1}(\mathbf{I} - \mathbf{A})\mathbf{e} = \mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e}$ (without the leading $1 +$), and its $m$-th central moment is $(1 - \mathbf{a}\mathbf{e})(-M_1)^m + \mathbf{a}\sum_{j=0}^m b_{m,j,1 - M_1}\mathbf{A}^j(\mathbf{I} - \mathbf{A})^{-j}\mathbf{e}$.
- **Counterexample**: `Papers.arxiv_2206_08837.erratum_centralMoment_phd_counterexample` (`Papers/arxiv_2206_08837/CentralMoments.lean`) instantiates a $1 \times 1$ sub-stochastic pair $\mathbf{a} = (1/3)$, $\mathbf{A} = (1/2)$, where $M_1(X_{\mathbf{a},\mathbf{A}}) = 2/3 \neq 5/3 = 1 + \mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e}$, and substituting the true mean $M_1 = 2/3$ into the printed second central moment expression yields $69/27 \neq 42/27 = C_2(X_{\mathbf{a},\mathbf{A}})$.
- **Amended formalization**: `shiftedPhaseTypeMoment` and `shiftedPhaseTypeCentralMoment` (`Papers/arxiv_2206_08837/CentralMoments.lean`), using $M_1(X_{\mathbf{a},\mathbf{A}}) = \mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e}_{\dim(\mathbf{A})}$, $(-M_1)^m$, and parameter $1 - M_1$.

## Source & Attribution

- **Title**: *Moment Generating Stirling Numbers and Applications*
- **Author(s)**: Ludwig Frank
- **Copyright**: Copyright © 2022 Ludwig Frank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08837 (`arXiv:2206.08837v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All declarations are isolated inside `namespace Papers.arxiv_2206_08837` and exported through the barrel module `Papers/arxiv_2206_08837.lean`. Every compiled definition, lemma, theorem, and corollary in Sections 2 and 3 of `main.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Combinatorial theory (Section 2)**: Moment generating Stirling numbers of the second kind $b_{i,j,k}$ (`momentStirlingSecond`) over arbitrary commutative rings, boundary evaluations, triangular recurrences, connection to Hsu--Shiue and degenerate weighted Stirling numbers (`PaperLib.Combinatorics.Enumerative.DegenerateStirling`), first-, second-, and third-parameter summation and binomial-inversion identities, cardinality interpretations (`PaperLib.Combinatorics.Enumerative.Twelvefold`), moment generating Stirling numbers of the first kind $c_{i,j,k}$ (`momentStirlingFirst`) and orthogonality/inversion, multinomial representations, and ordinary, exponential, double exponential, binomial, and mixed generating functions (`PaperLib.Combinatorics.Enumerative.StirlingGenerating`).
- **Discrete-time Markov chains & probability distributions (Section 3)**: Block-partitioned transition matrices on `M ⊕ M'` (`ProbabilityTheory.IsStochasticMatrix`, `TauCeti.Probability.markovChainLaw`), $k$-th passage times $\mathcal{N}_k$ and $k$-th recurrence times $\mathcal{R}_k$, first passage/recurrence probabilities and shifted discrete phase-type distributions, Neumann-series resolvent $(\mathbf{I} - \mathbf{P}_M)^{-1}$ and closed moment formulas for $\mathcal{N}_1$ and $\mathcal{R}_1$, discrete renewal convolutions, summability of all orders and recursive moment formulas, closed higher-order recurrence and passage moment formulas under $M$- and $\overline{M}$-commutability and constant row-sum specializations (including alternating negative binomial and negative binomial distributions), and the factorial-to-central moment transform applied to binomial, Poisson, negative binomial, alternating negative binomial, discrete uniform, shifted discrete phase-type, and single-state recurrence distributions.
- **Source discrepancies**: Five typographical or algebraic discrepancies in the compiled preprint (Eqs. (2.55)--(2.57), Eq. (3.31), and Theorem 3.8f / Eq. (3.37)) are repaired with sharp statements and documented in `## Formalization Notes`, including four compiling Lean counterexamples on genuine carriers.

## Module Map

| Source Section (`main.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Public entry point | `Papers/arxiv_2206_08837.lean` | Re-exports all twelve submodules |
| Section 2.1 (lines 65--200) | `Papers/arxiv_2206_08837/Basic.lean` | Definition (Eq. (2.1)), boundary values (Lemma 2.1, Eqs. (2.2)--(2.6)), recurrences (Theorem 2.2, Eqs. (2.7)--(2.9)), corollaries (Corollary 2.3, Eqs. (2.10)--(2.16)), Hsu--Shiue scaling, first-parameter sums (Corollaries 2.4--2.6, Theorem 2.5, Eqs. (2.17)--(2.27)) |
| Section 2.1 (lines 201--354) | `Papers/arxiv_2206_08837/Inversion.lean` | Second- and third-parameter sums, binomial inversions (Theorems 2.7--2.15, Corollaries 2.8, 2.10, 2.14, Eqs. (2.28)--(2.43)), and alternating sums |
| Section 2.1 (lines 76--81, 310, 356--392) | `Papers/arxiv_2206_08837/FirstKind.lean` | Finite-function cardinality interpretations (Eq. (2.1), Theorem 2.12), Corollary 2.16 (Eqs. (2.44)--(2.45)), MSN1s $c_{i,j,k}$ (Eq. (2.47)), and orthogonality (Theorem 2.17, Eq. (2.48)) |
| Section 2.2 (lines 393--438) | `Papers/arxiv_2206_08837/Multinomial.lean` | Multinomial representations (Theorem 2.18, Corollary 2.19, Eqs. (2.49)--(2.51)) |
| Section 2.2 (lines 439--493) | `Papers/arxiv_2206_08837/GeneratingFunctions.lean` | Generating functions (Theorem 2.20, Eqs. (2.52)--(2.57)) and counterexamples for Eqs. (2.55)--(2.57) |
| Section 3 (lines 495--564) | `Papers/arxiv_2206_08837/MarkovChainPassage.lean` | Block DTMC path laws, $\mathcal{N}_k$ and $\mathcal{R}_k$, Lemma 3.1 (Eqs. (3.3)--(3.6)), shifted phase-type PMF |
| Section 3 (lines 565--616) | `Papers/arxiv_2206_08837/MarkovChainMoments.lean` | Neumann resolvent $(\mathbf{I} - \mathbf{P}_M)^{-1}$, Lemma 3.2 (Eqs. (3.9)--(3.11)), Theorem 3.3 (Eqs. (3.12)--(3.13)) |
| Section 3 (lines 539, 617--630) | `Papers/arxiv_2206_08837/MarkovRenewal.lean` | Discrete renewal convolutions for $P(\mathcal{R}_{k+1} = n)$ and $P(\mathcal{N}_{k+1} = n)$ |
| Section 3 (lines 617--636) | `Papers/arxiv_2206_08837/MarkovRecursion.lean` | Moment summability, iterative moment recursions (Lemma 3.4, Eqs. (3.14)--(3.15)), $M$- and $\overline{M}$-commutability |
| Section 3 (lines 637--763) | `Papers/arxiv_2206_08837/MarkovCommutable.lean` | Closed formulas for $M_m(\mathcal{R}_k)$ and $M_m(\overline{\mathcal{R}}_k)$ (Theorem 3.5, Eqs. (3.16)--(3.18)) |
| Section 3 (lines 764--862) | `Papers/arxiv_2206_08837/MarkovPassageMoments.lean` | Closed formulas for $M_m(\mathcal{N}_k)$ (Theorem 3.6, Eqs. (3.22)--(3.25)) |
| Section 3 (lines 864--937) | `Papers/arxiv_2206_08837/CentralMoments.lean` | Factorial-to-central moment transform (Theorem 3.7, Eq. (3.28)), Theorem 3.8a--g (Eqs. (3.32)--(3.38)), and counterexample for item f) |
