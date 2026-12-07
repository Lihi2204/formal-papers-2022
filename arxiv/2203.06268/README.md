# Enumerating Coprime Permutations (`arXiv:2203.06268v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ashwin Sah and Mehtaab Sawhney, *"Enumerating coprime permutations"* (`arXiv:2203.06268v2`, DOI `10.1112/mtk.12159`, *Mathematika*, 2022), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

Let $C(n)$ denote the number of permutations $\pi$ of $[n] = \{1, \dots, n\}$ such that $\gcd(i, \pi(i)) = 1$ for every $1 \le i \le n$ (`Papers.arxiv_2203_06268.coprimePermCount`), and let
$$c = \frac{1}{2}\prod_{p > 2} \frac{(p-1)^{2(1-1/p)}}{p(p-2)^{1-2/p}}$$
(`Papers.arxiv_2203_06268.coprimeConst`). The formalization establishes Theorem 1.2 of the paper under standard Lean axioms:

- **`Papers.arxiv_2203_06268.coprimePermCount_main_bounds`** (`Papers/arxiv_2203_06268/MainTheorem.lean`): For all sufficiently large $n$,
  $$n!\,\Bigl(c - \exp\bigl(-2^{-13}\sqrt{\log n\,\log\log n}\bigr)\Bigr)^n \le C(n) \le n!\,\Bigl(c + \exp\bigl(-2^{-13}\sqrt{\log n\,\log\log n}\bigr)\Bigr)^n.$$
- **`Papers.arxiv_2203_06268.coprimePermCount_asymptotic`** (`Papers/arxiv_2203_06268/MainTheorem.lean`):
  $$\lim_{n \to \infty} \left(\frac{C(n)}{n!}\right)^{1/n} = c,$$
  resolving Pomerance's conjecture.

## Module Structure

- **`Papers/arxiv_2203_06268/Defs.lean`** (Section 1 & Section 3.1, Lemma 3.1): Core definitions (`IsCoprimePerm`, `coprimePermCount`, `IsCoprimeOddBij`, `coprimeOddCount`), Pomerance's even-odd reduction $C(2n) = C_0(n)^2$ (`coprimePermCount_two_mul`) and $C(2n+1) \ge 2 C_0(n-1)^2$ (`coprimePermCount_two_mul_add_one`), and asymptotic growth parameters $W(n)$, $k(n)$, $\alpha(n)$.
- **`Papers/arxiv_2203_06268/PrimeConstant.lean`** (Section 1 & Preliminaries): Local Euler factors $f(p)$ (`coprimeConstFactor`), infinite products $c$ (`coprimeConst`) and $c_0$ (`coprimeOddConst`), $c = \frac{1}{2} c_0$ (`coprimeConst_eq_half_mul_odd`), entropy factorizations, and Mertens estimates.
- **`Papers/arxiv_2203_06268/BucketSizes.lean`** (Section 2.1, Lemma 2.1 & Section 3.1, Lemmas 3.2 and 3.4): Small-prime divisibility classes $A_S(n)$, $B_S(n)$, $C_S(n)$, expected weights, Bonferroni inclusion-exclusion size bounds, and large-prime divisibility bounds.
- **`Papers/arxiv_2203_06268/EntropyBound.lean`** (Section 2.2): Profile counting, Stirling bounds, and information-theoretic entropy subadditivity.
- **`Papers/arxiv_2203_06268/UpperBound.lean`** (Section 2.2): Complete proof of the upper bound $C(n) \le n!\,(c + \exp(-2^{-11}\sqrt{\log n\,\log\log n}))^n$ (`coprimePermCount_upper_bound`).
- **`Papers/arxiv_2203_06268/Chernoff.lean`** (Section 3.1, Lemma 3.6): Multiplicative Chernoff bounds for independent `[0, 1]` sums, finite product PMFs, and hypergeometric permutation slices.
- **`Papers/arxiv_2203_06268/Matchings.lean`** (Section 3.1, Lemma 3.5): Alon–Rödl–Ruciński bipartite $k$-factor existence via max-flow/min-cut and the $((n - 2\Delta)/e)^n$ perfect matching lower bound (`card_perfectMatchings_ge`).
- **`Papers/arxiv_2203_06268/Assignment.lean`** (Section 3.2, Lemma 3.7): Existence of balanced small-prime label assignments $\varphi_1 \colon [n] \to \mathcal{M}_B$ and $\varphi_2 \colon [n]_{\mathrm{o}} \to \mathcal{M}_C$ (`exists_balancedAssignment`).
- **`Papers/arxiv_2203_06268/LowerBoundProcedure.lean`** (Section 3.2, Equation (3.1)): Randomized template matching procedure $(\sigma, R_B, R_C)$, existence of balanced templates (`eventually_exists_isBalancedTemplate`), and the reconstruction upper bound (`card_procedureRun_le_reconstruction`).
- **`Papers/arxiv_2203_06268/LowerBound.lean`** (Section 3.2, Equation (3.2)): Hypergeometric missing-edge degree concentration and lower bound on valid procedure runs (`eventually_card_procedureRun_ge`).
- **`Papers/arxiv_2203_06268/OddEntropyBound.lean`** (Section 3.2): Odd-prime joint entropy product identities and Stirling factorial lower bounds for $B_S(n)$ and $C_S(n)$.
- **`Papers/arxiv_2203_06268/PairFactorialBound.lean`** (Section 3.2): Factorial-to-entropy bound for the pair-intersection counts $\beta(S_1, S_2)$ (`eventually_prod_beta_factorial_ratio_ge`).
- **`Papers/arxiv_2203_06268/MainTheorem.lean`** (Section 3.2 & Theorem 1.2): Truncated and asymptotic lower bounds on $C_0(n)$ and $C(n)$, completing `coprimePermCount_main_bounds` and `coprimePermCount_asymptotic`.
- **`Papers/arxiv_2203_06268.lean`**: Public root barrel re-exporting all 13 modules.

## Formalization Notes

- **Lemma 3.4 (large-prime divisibility bounds in odd-prime buckets)**: In the printed statement of Lemma 3.4 for $W < p' \le n^{1/3}$ and $|S| < k$, the upper bounds are written as $|B_S \cap \{m \colon p' \mid m\}| \le 2|A_S|/p'$ and $|C_S \cap \{m \colon p \mid m\}| \le 2|B_S|/p'$, and for $p' > n^{1/3}$ the second bound is written as $|C_S \cap \{m \colon p \mid m\}| \le 2n^{2/3}$. Here $A_S$ is a minor typographical slip for $B_S$ (since $B_S$ and $C_S$ are indexed by subsets $S \subseteq \mathcal{P}_W' = \mathcal{P}_W \setminus \{2\}$, as reflected in the paper's proof, which expands over $\mathcal{P}_W' \setminus S$), and $p$ in the $C_S$ inequalities is a minor typographical slip for $p'$. In `Papers/arxiv_2203_06268/BucketSizes.lean`, we formalize the intended bounds $|B_S \cap \{m \colon p' \mid m\}| \le 2|B_S|/p'$ (`eventually_card_classB_dvd_le`) and $|C_S \cap \{m \colon p' \mid m\}| \le 2|C_S|/p'$ (as well as $\le 2|B_S|/p'$, `eventually_card_classC_dvd_le`) for $W < p' \le n^{1/3}$, along with the $p' > n^{1/3}$ bounds (`card_classB_dvd_le_of_gt_cbrt` and `card_classC_dvd_le_of_gt_cbrt`).

## Source & Attribution

- **Source paper**: Ashwin Sah, Mehtaab Sawhney, *"Enumerating coprime permutations"*, `arXiv:2203.06268v2` (`https://arxiv.org/abs/2203.06268`), DOI `https://doi.org/10.1112/mtk.12159`, *Mathematika* 68 (2022), no. 4, 1085–1104.
- **License & provenance**: The arXiv source submission (the source archive) is dedicated to the public domain under CC0 1.0 (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code `https://creativecommons.org/publicdomain/zero/1.0/legalcode`) and provided without warranties. This AI-generated Lean 4 formalization is an adapted work; no endorsement by the original authors is implied.
