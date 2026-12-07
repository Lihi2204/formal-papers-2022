# Elementary Continued Fractions for Linear Combinations of Zeta and $L$ Values (`arXiv:2212.01095v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Henri Cohen, *Elementary Continued Fractions for Linear Combinations of Zeta and $L$ Values*, `arXiv:2212.01095v1` (`main.tex`).

Below we record minor typographical and boundary discrepancies observed in the compiled source text of `arXiv:2212.01095v1`, together with compiling Lean counterexample witnesses and the corresponding amended statements proved under standard Lean axioms in `namespace Papers.arxiv_2212_01095`.

### 1. Section 1 — Initial Partial Denominator in the Prototypical Polynomial Continued Fraction (`main.tex`, lines 207–210)

- **Compiled source text**: For $S = \sum_{n \ge 1} 1 / P(n)$ with $\deg P = k \ge 2$, lines 207–210 write $S = [[0, P(n) + P(n - 1)], [1, -P(n)^2]]$ (and analogously for $\sum_{n \ge 1} (-1)^{n - 1} / P(n)$), citing Euler's lemma (Lemma 1.1, lines 151–156).
- **Note**: Under the polynomial continued-fraction convention $S = [[a(0), A(n)], [b(0), B(n)]]$ introduced on lines 142–143 (setting $a(n) = A(n)$ for every $n \ge 1$), the first partial denominator is $a(1) = P(1) + P(0)$, whereas Lemma 1.1 sets $f(0) = 0$ by convention so that $a(1) = f(1) + z f(0) = P(1)$. When $P(0) S \neq 0$, evaluating $A(1) = P(1) + P(0)$ shifts the limit from $S$ to $S / (1 + P(0) S)$ (and to $S / (1 - P(0) S)$ in the alternating case).
- **Counterexample witness**: `Papers.arxiv_2212_01095.prototypical_polyCF_ne_tsum_example` (`Papers/arxiv_2212_01095/Basic.lean`) verifies at $P(X) = X^2 + 1$ ($\deg P = 2$, $P(n) > 0$ for $n \ge 1$, $P(0) = 1$) that `polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)` converges to $S / (1 + S) \neq S$, where $S = \sum_{n \ge 1} 1 / (n^2 + 1) > 0$.
- **Amended statements**: `convergesTo_prototypical_polyCF2_pos` and `convergesTo_prototypical_polyCF2_alt` (`Basic.lean`) prove convergence to $S$ when $a(1) = P(1)$ (`polyCF2`); `convergesTo_prototypical_pos_of_eval_zero` and `convergesTo_prototypical_alt_of_eval_zero` prove convergence of `polyCF` to $S$ when $P(0) = 0$; and `convergesTo_prototypical_pos` and `convergesTo_prototypical_alt` establish the general limit $S / (1 \pm P(0) S)$.

### 2. Section 3 — Sign of the Initial Term in Corollary 3.3, Family 4 (`main.tex`, line 342)

- **Compiled source text**: Line 342 states
  $$\sum_{j = 0}^k (-4)^j \zeta(4(k - j) + 3) = [[4^k, R_4(n)], [1, -n^{8k + 6}]].$$
- **Note**: The initial term $a(0)$ coming from the telescoping partial-fraction decomposition for $P(x) = 2x^2 - 2x + 1$ is $(-4)^k$ rather than $4^k$. This agrees with $4^k$ for even $k$, and differs by $2 \cdot 4^k$ for odd $k$. Note that the concrete $k = 1$ example on line 361 ($4\zeta(3) - \zeta(7) = [[4, \dots], [-1, -n^{14}]]$) uses the negated amended constant $-(-4)^1 = 4$.
- **Counterexample witness**: `Papers.arxiv_2212_01095.corollary_family4_printed_ne_at_one` (`Papers/arxiv_2212_01095/ZetaFamilies.lean`) proves at $k = 1$ that the printed continued fraction with $a(0) = 4$ converges to $8 + (\zeta(7) - 4\zeta(3))$ and therefore does not converge to $\zeta(7) - 4\zeta(3)$.
- **Amended statements**: `convergesTo_corollary_family4_repaired` (`ZetaFamilies.lean`) proves the identity with $a(0) = (-4)^k$ for all $k \in \mathbb{N}$, and `convergesTo_corollary_family4_printed_even` records the printed formula for even $k$.

### 3. Section 3 — Typographical Exponent in Corollary 3.3, Family 5 (`main.tex`, line 345)

- **Compiled source text**: Line 345 defines
  $$R_5(x) = \frac{x^{6k + 5}(x^2 + x + 1) + (x - 1)^{6k + 5}(x^3 - 3x + 3)}{x^2 - x + 1}.$$
- **Note**: For $P(x) = x^2 - x + 1$, the shifted polynomial in Proposition 2.1 is $P(x - 1) = (x - 1)^2 - (x - 1) + 1 = x^2 - 3x + 3$ rather than $x^3 - 3x + 3$ (cf. $R_8(x)$ on line 351 and the $k = 0$ specialization on line 362). With $x^3 - 3x + 3$, the denominator $x^2 - x + 1$ does not divide the numerator, and evaluating the rational quotient pointwise on $n \ge 1$ changes the continued-fraction limit.
- **Counterexample witnesses**: At $k = 0$, `Papers.arxiv_2212_01095.corollary_family5_printed_not_dvd_zero` (`ZetaFamilies.lean`) proves non-divisibility in $\mathbb{Q}[X]$ (remainder $x - 1$), and `Papers.arxiv_2212_01095.corollary_family5_printed_seqCF_ne_zero` proves that the continued fraction with pointwise rational partial denominators $R_5^{\mathrm{pr}}(n)$ ($n \ge 1$) does not converge to $\zeta(5) - \zeta(3)$.
- **Formalized statement**: `convergesTo_corollary_family5_repaired` (`ZetaFamilies.lean`) proves Family 5 for all $k \in \mathbb{N}$ using `zetaQuotR5` with $x^2 - 3x + 3$.

### 4. Section 4 — Principal-Character Term for $k = 0$ in the Digamma Formula (`main.tex`, lines 379–380)

- **Compiled source text**: After stating for $k \ge 1$ (line 378) that
  $$\psi^{(k)}(r / m) = (-1)^{k - 1} \frac{k! m^{k + 1}}{\varphi(m)} \sum_{\chi \bmod m} \overline{\chi}(r) L(\chi, k + 1),$$
  lines 379–380 state that for $k = 0$ the same formula holds if $L(\chi_0, 1)$ is interpreted as
  $$L(\chi_0, 1) = \sum_{d \mid m} \frac{\mu(d)}{d}\log d - \frac{\varphi(m)\log m}{m}.$$
- **Note**: With the $k = 0$ prefactor $(-1)^{-1} m / \varphi(m) = -m / \varphi(m)$ from line 378, this expression omits the Euler–Mascheroni term $(\varphi(m) / m)\gamma$ and has the opposite sign on the logarithmic terms. (All eight entries of the $\psi(r / m) + \gamma$ column in the table on lines 392–399 hold as printed.)
- **Counterexample witnesses**: `Papers.arxiv_2212_01095.digamma_orthogonality_cohen_ne_at_one` (`Papers/arxiv_2212_01095/PolygammaValues.lean`) shows at $m = 1, r = 1$ that the printed right-hand side evaluates to $0 \neq -\gamma = \psi(1)$, and `Papers.arxiv_2212_01095.digamma_orthogonality_cohen_ne_at_one_half` shows at $m = 2, r = 1$ that it evaluates to $+2\log 2 \neq -\gamma - 2\log 2 = \psi(1 / 2)$.
- **Formalized statement**: Defining `repairedPrincipalLOne m` as $(\varphi(m) / m)(\gamma + \log m) - \sum_{d \mid m} (\mu(d) / d)\log d$, `polygamma_zero_rat_eq_repaired_sum` (`PolygammaValues.lean`) proves the exact $k = 0$ identity for all coprime $1 \le r \le m$.

### 5. Section 5 — Secondary Expansion of $d(n)$ (`main.tex`, line 465)

- **Compiled source text**: Line 465 writes $R(n) = a(n) + r(n)$ and $d(n) = r(n) R(n + 1) - b(n) = r(n)(a(n + 1) + b(n + 1)) - b(n)$.
- **Note**: Substituting $R(n + 1) = a(n + 1) + r(n + 1)$ into $r(n) R(n + 1) - b(n)$ gives $r(n)(a(n + 1) + r(n + 1)) - b(n)$ rather than $r(n)(a(n + 1) + b(n + 1)) - b(n)$.
- **Counterexample witness**: `Papers.arxiv_2212_01095.bauerMuir_d_typo_counterexample` (`Papers/arxiv_2212_01095/BauerMuir.lean`) exhibits $a, b, r$ on `[[0, 1], [1, n^2]]` with $R(1) \neq 0$ and $\forall n \ge 1,\, d(n) \neq 0$ for which $r(1) R(2) - b(1) = 2$ while $r(1)(a(2) + b(2)) - b(1) = 4$.
- **Amended definition**: `bauerMuirD` (`BauerMuir.lean`) defines $d(n) = r(n) R(n + 1) - b(n)$.

### 6. Section 5 — Scaling Factor $R(1)^{-1}$ in Proposition 5.1 (`main.tex`, line 480)

- **Compiled source text**: Proposition 5.1 (lines 478–480) states that for $n \ge 2$, $(P(n), Q(n)) = (p(n + 1), q(n + 1)) + r(n + 1)(p(n), q(n))$.
- **Note**: Because $A(0), B(0), A(1)$ on lines 471–472 normalize the initial step by dividing by $R(1)$ (and $R(1)^2$ in $B(0)$), both continuants carry an overall factor $R(1)^{-1}$: $(P(n), Q(n)) = R(1)^{-1}\big((p(n + 1), q(n + 1)) + r(n + 1)(p(n), q(n))\big)$ for all $n \ge 0$. (This common factor cancels in every convergent $P(n) / Q(n)$.)
- **Counterexample witness**: `Papers.arxiv_2212_01095.bauerMuir_unscaled_continuants_counterexample` (`BauerMuir.lean`) shows on `[[0, 1], [1, n^2]]` with $r(n) = n$ ($R(1) = 2$, $d(n) = 2n \neq 0$, both continued fractions converging to $\log 2$) that $Q(2) = 6 \neq 12 = q(3) + r(3) q(2)$.
- **Amended statements**: `bauerMuirCF_nums` and `bauerMuirCF_dens` (`BauerMuir.lean`) prove the $R(1)^{-1}$-scaled identity for all $n \ge 0$, and `bauerMuirCF_nums_of_R_one_eq_one` and `bauerMuirCF_dens_of_R_one_eq_one` specialize to the unscaled formula when $R(1) = 1$.

### 7. Section 5 — Limit Equality Criterion in Proposition 5.1 (`main.tex`, lines 481–482)

- **Compiled source text**: Lines 481–482 state: "In particular, if $p(n)/q(n)$ and $P(n)/Q(n)$ both tend to a limit as $n \to \infty$, these limits are equal."
- **Note**: Under the standing assumptions $R(1) \neq 0$ and $\forall n \ge 1,\, d(n) \neq 0$ alone, cancellation in $Q(n) = R(1)^{-1}(q(n + 1) + r(n + 1) q(n))$ can prevent the convex-combination weights from remaining bounded, shifting the limit of $P(n) / Q(n)$ away from that of $p(n) / q(n)$.
- **Counterexample witness**: `Papers.arxiv_2212_01095.bauerMuir_limit_ne_counterexample` (`BauerMuir.lean`) constructs $r(1) = 1$, $r(n) = -n - (-1)^n$ ($n \ge 2$) on `[[0, 1], [1, n^2]]`, satisfying $R(1) = 2 \neq 0$, $d(1) = -3 \neq 0$, $d(n) = -1 \neq 0$ ($n \ge 2$), and nonvanishing of all denominators $q(n)$ and $Q(n)$, with $p(n) / q(n) \to \log 2$ while $P(n) / Q(n) \to 1 + \log 2 \neq \log 2$.
- **Amended statements**: `convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero` and `convergesTo_bauerMuirCF_iff_of_det_tendsto_zero` (`BauerMuir.lean`) establish equality of limits whenever $P(n) / Q(n) - p(n) / q(n) \to 0$, and `ConvergesTo.bauerMuirCF_of_nonneg` proves unconditional limit transfer whenever $q(n) > 0$ and $r(n + 1) \ge 0$ eventually.

## Source & Attribution

- **Title**: *Elementary Continued Fractions for Linear Combinations of Zeta and L Values*
- **Author(s)**: Henri Cohen
- **Copyright**: Copyright © 2022 Henri Cohen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01095 (`arXiv:2212.01095v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All mathematical definitions, propositions, lemmas, corollaries, concrete continued-fraction examples, and proofs in `arXiv:2212.01095v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2212_01095` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the compiled source text exhibits minor typographical or boundary discrepancies (documented in `## Formalization Notes`), both concrete counterexamples demonstrating the literal printed discrepancies and proofs of the amended statements are formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Basic.lean](Papers/arxiv_2212_01095/Basic.lean) | Continued-fraction constructors (`cohenCF`, `seqCF`, `polyCF`, `polyCF2`), continuant & determinant identities, canonical zeta/Dirichlet $L$-constants, Euler's series transformation (Lemma 1.1), equivalence transformations (Lemma 1.2), introductory CFs ($\zeta(2)$, $\zeta(k)$, $\zeta(2)+\zeta(3)$), rational periods (Definition 1.3), and prototypical $(k, 2k)$ bounds. |
| [PolynomialMultipliers.lean](Papers/arxiv_2212_01095/PolynomialMultipliers.lean) | Algebraic theory of polynomial multipliers (`IsPolyMultiplier`, `multiplierQuot`), coprimality of $P(x)$ and $P(x+1)$ (Remark 1), critical-line root localization and Bogdanov symmetry $P(1-x)=(-1)^d P(x)$ (Remark 2), partial-fraction decompositions, and sharp degree bounds. |
| [MultiplierSeries.lean](Papers/arxiv_2212_01095/MultiplierSeries.lean) | Convergence, bidegree bounds, and rational-period (`IsRationalPeriodLe k`) theorems for positive-sign (Proposition 2.1) and alternating-sign (Proposition 2.2) polynomial multipliers. |
| [ZetaFamilies.lean](Papers/arxiv_2212_01095/ZetaFamilies.lean) | Multiplier classifications (Propositions 3.1 and 3.2), positive zeta continued-fraction Families 1–5 of Corollary 3.3, and counterexamples plus repairs for Families 4 and 5. |
| [AlternatingZetaFamilies.lean](Papers/arxiv_2212_01095/AlternatingZetaFamilies.lean) | Alternating zeta continued-fraction Families 6–8 of Corollary 3.3 and all 10 concrete continued-fraction examples of Section 3. |
| [PolygammaValues.lean](Papers/arxiv_2212_01095/PolygammaValues.lean) | Character-orthogonality formulas for $\psi^{(k)}(r/m)$, $k = 0$ principal-character counterexamples and repair, and all 24 table evaluations of $\psi(r/m)+\gamma$, $\psi'(r/m)$, and $\psi''(r/m)$ for $\varphi(m) \le 2$. |
| [BauerMuir.lean](Papers/arxiv_2212_01095/BauerMuir.lean) | Bauer–Muir acceleration (Proposition 5.1) with formalization notes counterexamples and sharp criteria, plus convergence of the base $\psi'(z)$ and $\psi''(z)$ continued fractions for $z > 1/2$. |
| [PolygammaContinuedFractions.lean](Papers/arxiv_2212_01095/PolygammaContinuedFractions.lean) | Shifted $\psi'(z)$ and $\psi''(z)$ continued fractions ($z > 1/2 - k$), $k$-parameter rational families, and all 12 concrete simplified continued fractions for $8\zeta(2)\pm 9G_3$, $3\zeta(2)\pm 4G$, $8\zeta(2)\pm 15G_3$, $39\zeta(3)\pm 2\pi^3/\sqrt{3}$, $28\zeta(3)\pm \pi^3$, and $91\zeta(3)\pm 6\pi^3/\sqrt{3}$. |
| [AcceleratedExamples.lean](Papers/arxiv_2212_01095/AcceleratedExamples.lean) | Iterated Bauer–Muir families and explicit specializations for $\log 2$, $\pi^2/6$ (positive and alternating series), and $\zeta(3)$ (Section 5, Examples 1, 2, 3, and 5). |
| [AcceleratedCatalan.lean](Papers/arxiv_2212_01095/AcceleratedCatalan.lean) | Iterated `polyCF2` and symmetric `polyCF` Bauer–Muir families for Catalan's constant $G$, including the reverse Bauer–Muir $k = 0$ case and self-contained convergence proof via $k \to \infty$ (Section 5, Example 4). |
