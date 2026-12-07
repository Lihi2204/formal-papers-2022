# On the General Smarandache's Sigma Product of Digits (`arXiv:2203.07227v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luca Onnis, *On the general Smarandache's sigma product of digits* (`arXiv:2203.07227v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems. All definitions, lemmas, theorems, corollaries, and unconditional resolutions of the paper's two conjectures live in `namespace Papers.arxiv_2203_07227`.

## Formalization Notes

The notes below record minor statement discrepancies, display typos, and proof-level adjustments encountered while formalizing Luca Onnis, *On the general Smarandache's sigma product of digits* (`arXiv:2203.07227v2`, `main.tex`). Every amended statement is proved under standard Lean axioms together with a machine-checked counterexample witness in `namespace Papers.arxiv_2203_07227`.

### 1. Odd Interval Contribution Sum Definition and Example (`main.tex`, lines 84–87 and 95)

- **Source (`arXiv:2203.07227v2`, Definition 3(2), lines 84–87)**:
  > Let $d,e\in\mathbb{N}$ even numbers and $b(n)$ be the $n$th term of the Smarandache's odd sequence; we define $C(b\rightarrow c)$ as the sum of the "contributes" of all the odd numbers from $b$ to $c$. So:
  > $$C(d\rightarrow e) = b\Bigl(\Bigl\lceil\frac{e}{2}\Bigr\rceil\Bigr)-b\Bigl(\Bigl\lceil\frac{d}{2}\Bigr\rceil-1\Bigr)$$
  And on line 95, the accompanying example reads:
  > $$C(3\rightarrow 7) = 3+5+7 = a(4)-a(1)$$
- **Note**:
  1. In Definition 3(2), the endpoints $d, e$ are intended to be odd integers (matching line 95 and Section 3), and "$C(b\rightarrow c)$" in the prose is a typo for "$C(d\rightarrow e)$". For even endpoints $d = 2, e = 6$, the sum of digit products of odd integers in $[2, 6]$ is $C(3) + C(5) = 8$, whereas $b(\lceil 6/2 \rceil) - b(\lceil 2/2 \rceil - 1) = b(3) - b(0) = 9 - 0 = 9$.
  2. In the example on line 95, $a(4) - a(1) = 20 - 2 = 18 \neq 15$, whereas $b(4) - b(1) = 16 - 1 = 15$ is intended.
- **Formalization & Counterexample Witnesses**:
  - `Papers.arxiv_2203_07227.oddContribSum` (`Defs.lean`) defines $C(d \rightarrow e)$ directly as the sum of `digitProd` over all odd integers in $[d, e]$.
  - `Papers.arxiv_2203_07227.oddContribSum_eq_sub` (`Defs.lean`) proves the difference formula $b((e+1)/2) - b((d+1)/2 - 1)$ for odd $d \le e$, and `Papers.arxiv_2203_07227.oddContribSum_example` verifies $C(3 \rightarrow 7) = b(4) - b(1) = 15$.
  - `Papers.arxiv_2203_07227.errata_def3_oddContribSum_even_endpoints` and `Papers.arxiv_2203_07227.errata_def3_example_typo` (`RatioAndLimit.lean`) verify the discrepancies at $(d, e) = (2, 6)$ and $(3, 7)$.

### 2. Domain Convention $\mathbb{N} = \{1, 2, \dots\}$ and Proof of Upper Bounds (`main.tex`, Theorems 3 and 5, lines 343–379 and 513–543)

- **Source (`arXiv:2203.07227v2`, Theorem 3 and Theorem 5)**:
  Throughout the paper, $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$ (as seen from the listed first terms $b(1)=1, c(1)=1$ on lines 59–63 and the expression $\log_{10}(n/5)$ in Theorem 5). Note that in the equality condition of Theorem 5 ($n = 5 \cdot 10^k$) and Theorem 3 ($n = 5 \cdot 10^k - 1$), the exponent $k$ ranges over $\{0, 1, 2, \dots\}$, since $n = 5$ ($b(5) = 25 = g(5)$) and $n = 4$ ($a(4) = 20 = f(4)$) correspond to $k = 0$.
- **Proof-level note**:
  The prose proofs of Theorems 3 and 5 argue by contradiction from monotonicity and the intersection locus alone, and line 542 asserts $b(5 \cdot 10^k + 1) = b(5 \cdot 10^k)$. While $2(5 \cdot 10^k) + 1 = 10^{k+1} + 1$ contains a zero digit for $k \ge 1$ (so $b(5 \cdot 10^k + 1) = b(5 \cdot 10^k)$ holds for $k \ge 1$), at $k = 0$ one has $b(6) = 26 \neq 25 = b(5)$ (and on line 536, "$a(n) > f(n)$" is a display typo for "$b(n) > g(n)$"). More generally, monotonicity of $a, f$ (or $b, g$) together with equality only at $5 \cdot 10^k - 1$ (or $5 \cdot 10^k$) does not by itself exclude $a(n) > f(n)$ on an entire interval between consecutive equality points.
- **Formalization & Counterexample Witness**:
  - Both Theorem 3 (`evenSigmaProd_upperBound_theorem`, valid for all $n \in \mathbb{N}$ including $n = 0$) and Theorem 5 (`oddSigmaProd_upperBound_theorem`, valid for all $n \ge 1$, guarding $n = 0$ in $\log_{10}(n/5)$) hold as stated and are proved in `UpperBounds.lean` by induction on the base-10 digit length via the leading-digit block recursions and strict concavity of `concaveGap`.
  - `Papers.arxiv_2203_07227.errata_thm5_proof_k0` (`RatioAndLimit.lean`) records $b(5 \cdot 10^0 + 1) \neq b(5 \cdot 10^0)$.

### 3. Odd-Index Display Typo in Section 4.3 (`main.tex`, line 581)

- **Source (`arXiv:2203.07227v2`, Section 4.3, Lemma 6 proof, line 581)**:
  > $$c(n)=c(2n_2+1)=c(2n_2)+C(2n_2)=a(n_2)+b(n_2)+C(2n_2)$$
- **Note**:
  The final summand writes $C(2n_2)$ instead of $C(2n_2 + 1) = C(n)$ (which is written accurately in the statement of Lemma 6 on line 565 and the concluding inequality on line 585). At $n_2 = 1$, $c(3) = 6 \neq 5 = c(2) + C(2)$.
- **Formalization & Counterexample Witness**:
  - `Papers.arxiv_2203_07227.generalSigmaProd_two_mul_add_one` (`Defs.lean`) and `Papers.arxiv_2203_07227.generalSigmaProd_le_upperBound_parity` (`GeneralSequence.lean`) prove the odd-index identity and parity upper bound with `digitProd n`.
  - `Papers.arxiv_2203_07227.errata_sec4_odd_step_typo` (`GeneralSequence.lean`) verifies the counterexample at $n_2 = 1$.

### 4. Pointwise Ratio Step in the Proof of Corollary 9 (`main.tex`, line 680)

- **Source (`arXiv:2203.07227v2`, Corollary 9 proof, lines 678–694)**:
  To deduce $\lim_{n \to +\infty} a(n)/b(n) = 4/5$ (while assuming Conjecture 8 for the lower bound $a(n)/b(n) \ge 4/5$), line 680 writes:
  > $$\frac{a(n)}{b(n)} \le \frac{\frac{5}{11}\bigl[45^{\log_{10}(\frac{n+1}{5})+1}-1\bigr]}{\frac{25}{44}\bigl[45^{\log_{10}(\frac{n}{5})+1}-1\bigr]}$$
- **Note**:
  Upper bounds $a(n) \le f(n)$ and $b(n) \le g(n)$ go in the same direction and therefore do not imply $a(n)/b(n) \le f(n)/g(n)$ pointwise. For instance, at $n = 14$, $a(14)/b(14) = 80/82 \approx 0.9756$, whereas $f(14)/g(14) \approx 0.8970 < a(14)/b(14)$.
- **Formalization & Counterexample Witness**:
  - `Papers.arxiv_2203_07227.ratio_mem_Icc` and `Papers.arxiv_2203_07227.ratio_mem_Ico_of_five_le` (`RatioAndLimit.lean`) prove Conjecture 8 unconditionally for all $n \ge 1$ and $n \ge 5$, respectively.
  - `Papers.arxiv_2203_07227.ratio_sub_four_fifths_le` and `Papers.arxiv_2203_07227.tendsto_evenSigmaProd_div_oddSigmaProd` (`RatioAndLimit.lean`) establish an explicit geometric upper bound $a(n)/b(n) - 4/5 \le (72/5)(1/5)^{k+1}$ for $n \ge 5 \cdot 10^k$ directly from the block-of-5 decomposition and prove $\lim_{n \to \infty} a(n)/b(n) = 4/5$ unconditionally.
  - `Papers.arxiv_2203_07227.errata_cor_t8_proof_ratio_bound` (`RatioAndLimit.lean`) proves `evenUpperBound 14 / oddUpperBound 14 < (evenSigmaProd 14 : ℝ) / (oddSigmaProd 14 : ℝ)`.

## Source & Attribution

- **Title**: *On the general Smarandache's sigma product of digits*
- **Author(s)**: Luca Onnis
- **Copyright**: Copyright © 2022 Luca Onnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07227 (`arXiv:2203.07227v2`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Highlights

Every formalizable definition, block identity, closed formula, analytic upper bound, and asymptotic limit in `arXiv:2203.07227v2` is formalized and proved under standard Lean axioms, and both conjectures stated in the paper are proved unconditionally:

1. **Core Digit-Product Sequences and Interval Contributions (`Defs.lean`)**:
   - Base-10 digit product `digitProd` ($C(p)$, using `Nat.digits 10 p` with $C(0) = 0$) and prefix digit product `prefixDigitProd`.
   - Even, odd, and general Smarandache sigma-product-of-digits sequences `evenSigmaProd` ($a(n) = \sum_{k=1}^n C(2k)$, OEIS A061077), `oddSigmaProd` ($b(n) = \sum_{k=1}^n C(2k-1)$, OEIS A061078), and `generalSigmaProd` ($c(n) = \sum_{k=1}^n C(k)$, OEIS A061076), together with verification of all initial terms and worked examples.
   - Interval contribution sums `evenContribSum` and `oddContribSum` ($C(b \to c)$), digit-product vanishing below canonical base-10 repunits `Nat.repunit 10` (from `PaperLib.Data.Nat.Repdigit`), and the analytic upper bound functions `evenUpperBound` ($f(n)$), `oddUpperBound` ($g(n)$), and `generalUpperBound` ($h(n)$) expressed via `Real.logb 10` and `Real.rpow`.

2. **Even and Odd Closed Base-10 Digit Formulas (`EvenSequence.lean`, `OddSequence.lean`)**:
   - Repunit block totals $C(\underbrace{1\dots1}_{k}2 \to \underbrace{9\dots9}_{k}8) = 4 \cdot 5^{k+1} \cdot 9^k$ (`evenContribSum_repunit_block`, Theorem 1) and $C(\underbrace{1\dots1}_{k} \to \underbrace{9\dots9}_{k}) = 5^{k+1} \cdot 9^{k-1}$ (`oddContribSum_repunit_block`, Eq. (4)), stated directly on `Nat.repunit 10`.
   - Exact cumulative sums $a(5 \cdot 10^m - 1) = \frac{5}{11}(45^{m+1} - 1)$ (`evenSigmaProd_five_mul_pow_sub_one_real`) and $b(5 \cdot 10^m) = \frac{25}{44}(45^{m+1} - 1)$ (`oddSigmaProd_five_mul_pow_real`).
   - Closed formulas for $a(n)$ from the base-10 digits of $2n$ (`evenSigmaProd_closed_formula`, Theorem 2) and for $b(n)$ from the base-10 digits of $2n - 1$ (`oddSigmaProd_closed_formula`, Theorem 4), plus the worked evaluations $a(3567) = 892466$ and $b(4637) = 1894354$.

3. **Sharp Analytic Upper Bounds and Equality Loci (`UpperBounds.lean`)**:
   - Strict concavity and endpoint positivity of the normalized leading-digit gap `concaveGap` on $[1/10, 1]$ (`strictConcaveOn_concaveGap`, `concaveGap_eq_zero_iff`).
   - Sharp upper bound $a(n) \le f(n)$ for all $n \in \mathbb{N}$ with equality iff $n = 5 \cdot 10^k - 1$ (`evenSigmaProd_upperBound_theorem`, Theorem 3).
   - Sharp upper bound $b(n) \le g(n)$ for all $n \ge 1$ with equality iff $n = 5 \cdot 10^k$ (`oddSigmaProd_upperBound_theorem`, Theorem 5).

4. **General Sequence Bounds and Unconditional Resolution of Conjecture 7 (`GeneralSequence.lean`, `GeneralUpperBound.lean`)**:
   - Parity decomposition `generalSigmaProd_parity_formula` and Lemma 6 (`generalSigmaProd_le_upperBound_parity`: $c(n) \le h(n)$ for even $n \ge 1$ and $c(n) \le h(n) + C(n)$ for odd $n \ge 1$).
   - Unconditional proof of Conjecture 7 (`generalSigmaProd_le_upperBound_of_not_pow_ten_sub_one`, for all $n \ge 1$), together with the converse strict reversal $h(10^k - 1) < c(10^k - 1)$ for all $k \ge 1$ (`generalUpperBound_lt_generalSigmaProd_pow_ten_sub_one`), yielding the exact characterization for all $n \ge 1$:
     $$c(n) \le h(n) \iff \neg \exists k \ge 1,\; n = 10^k - 1 \qquad (\text{`generalSigmaProd\_le\_upperBound\_iff`}).$$

5. **Unconditional Resolution of Conjecture 8 and Asymptotic Ratio Limit (`RatioAndLimit.lean`)**:
   - Block-of-5 proportionality $5a(5q) = 4b(5q)$ (`five_mul_evenSigmaProd_five_mul`) and global lower bound $4b(n) \le 5a(n)$ (`four_mul_oddSigmaProd_le_five_mul_evenSigmaProd`).
   - Unconditional proofs of both parts of Conjecture 8: $4/5 \le a(n)/b(n) \le 2$ for all $n \ge 1$ (`ratio_mem_Icc`) and $4/5 \le a(n)/b(n) < 1$ for all $n \ge 5$ (`ratio_mem_Ico_of_five_le`).
   - Quantitative geometric upper bound $a(n)/b(n) - 4/5 \le \frac{72}{5}(1/5)^{k+1}$ for $n \ge 5 \cdot 10^k$ (`ratio_sub_four_fifths_le`) and unconditional limit $\lim_{n \to \infty} a(n)/b(n) = 4/5$ (`tendsto_evenSigmaProd_div_oddSigmaProd`, Corollary 9).

Minor statement discrepancies and display typos in the source preprint are documented with formal counterexample witnesses in `## Formalization Notes`.

## File Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2203_07227.lean` | Umbrella module re-exporting all leaf modules |
| `Papers/arxiv_2203_07227/Defs.lean` | Digit products, $a(n), b(n), c(n)$, interval contribution sums, repunit vanishing, and $f(n), g(n), h(n)$ |
| `Papers/arxiv_2203_07227/EvenSequence.lean` | Theorem 1, cumulative sums, and closed digit formula for $a(n)$ (Theorem 2) |
| `Papers/arxiv_2203_07227/OddSequence.lean` | Odd repunit block sum (Eq. (4)), cumulative sums, and closed digit formula for $b(n)$ (Theorem 4) |
| `Papers/arxiv_2203_07227/UpperBounds.lean` | Concavity analysis of `concaveGap` and sharp upper bounds for $a(n)$ (Theorem 3) and $b(n)$ (Theorem 5) |
| `Papers/arxiv_2203_07227/GeneralSequence.lean` | Section 4 parity formulas, parity-split Lemma 6, Table 3 values, and leading-digit block recursion |
| `Papers/arxiv_2203_07227/GeneralUpperBound.lean` | Unconditional proof of Conjecture 7 and iff characterization of the $10^k - 1$ exceptions |
| `Papers/arxiv_2203_07227/RatioAndLimit.lean` | Unconditional proof of Conjecture 8, unconditional Corollary 9, and formalization notes witnesses |
| `## Formalization Notes` | Documentation of minor source discrepancies and formal counterexample witnesses |
