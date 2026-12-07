# On Power Values of Sum of Divisors Function in Arithmetic Progressions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sai Teja Somu and Vidyanshu Mishra, *"On Power Values of Sum of Divisors function in Arithmetic Progressions"* (`arXiv:2201.06939v2`, submitted 2022-01-03).

## Formalization Notes

The notes below record two discrepancies encountered while formalizing `arXiv:2201.06939v2` (*"On Power Values of Sum of Divisors function in Arithmetic Progressions"*, Sai Teja Somu and Vidyanshu Mishra), together with their formal counterexamples and amended statements in Lean 4.

### 1. Commutativity Hypothesis in Lemma 2 (`main.tex`, lines 126–128)

- **Source location**: Section 2, Lemma 2 (`\begin{LemmaMatomaki2}`, `main.tex`, lines 126–128 of `arXiv:2201.06939v2`), citing K. Matomäki, *On Carmichael numbers in arithmetic progressions*, J. Aust. Math. Soc. 94 (2013), 1–8 (cited as vol. 2 in the bibliography, line 260), Lemma 6.
- **Note**: Lemma 2 is stated *"For any multiplicative group $G$"* (with routine finiteness and nontriviality of $G$ implicit in $|G|$, $\Omega(|G|)$, and the existence of a nontrivial subgroup $H \le G$), omitting the hypothesis that $G$ is **abelian** (which is a standing assumption in Lemma 6 of Matomäki [M13]). Because subsequence products in a non-abelian group depend on the fixed order of elements in $A$, a sequence $A$ of nonidentity elements of length $|A| \ge s(G)$ in a finite nontrivial non-abelian group need not admit any nontrivial subgroup $H \le G$ covered by subsequence products of $A \cap H$.
- **Lean counterexample**: `Papers.arxiv_2201_06939.exists_nonabelian_counterexample_lemma2` in `Papers/arxiv_2201_06939/GroupThresholds.lean` constructs a finite nontrivial multiplicative group $G = A_4 \times (\mathrm{Sym}_3)^{17}$ and a sequence $A$ of nonidentity elements of length $2^{18} = 262{,}144 \ge s(G)$ such that for every nontrivial subgroup $H \le G$, some $h \in H$ is not equal to the product of any subsequence of $A$ contained in $H$ (including the empty subsequence).
- **Formalized statement**: `Papers.arxiv_2201_06939.exists_nontrivial_subgroup_sublist_prod_eq` (and `exists_nontrivial_subgroup_sublist_prod_eq_of_le`) in `Papers/arxiv_2201_06939/SubgroupSubsequence.lean` proves Lemma 2 with nonempty subsequences for every finite nontrivial commutative group (`[CommGroup G] [Fintype G] [Nontrivial G]`). In the paper, Lemma 2 is applied solely in Lemma 3 (`main.tex`, line 137) to the finite abelian group $(\mathbb{Z}/k\mathbb{Z})^{|S|} \times (\mathbb{Z}/t\mathbb{Z})$, so Lemma 3, Lemma 4, Theorem 1, Corollary 1, and Theorem 2 hold without modification.

### 2. Inclusion of $n = 0$ in Table 1 for $N(x; 7, 0, 2)$ (`main.tex`, lines 200–203)

- **Source location**: Section 3, Table 1 (`main.tex`, lines 200–203 of `arXiv:2201.06939v2`).
- **Note**: The paper fixes $\mathbb{N} = \{1, 2, 3, \ldots\}$ (`main.tex`, line 85) and defines $N(x; a, b, k)$ (`main.tex`, line 179, reading the typographical $n \equiv a \bmod b$ as the intended $n \equiv b \pmod a$) as the number of natural numbers $n \le x$ in the residue class for which $\sigma(n)$ is a perfect $k$-th power. At $x = 100$, Table 1 (line 202) reports $N(100; 7, 0, 2) = 2$ and $\frac{N(100; 7, 0, 2)}{N(100; 7, 1, 2)} = 1.0000\ldots$. Over positive integers $1 \le n \le 100$, the unique multiple of $7$ whose divisor sum $\sigma(n)$ is a square is $n = 70$ ($\sigma(70) = 144 = 12^2$), so $N(100; 7, 0, 2) = 1$ and $\frac{N(100; 7, 0, 2)}{N(100; 7, 1, 2)} = \frac{1}{2} = 0.5$ (the reported value $2$ comes from additionally counting $n = 0$ with $\sigma(0) = 0 = 0^2$).
- **Lean verification**: `Papers.arxiv_2201_06939.sigmaPowerProgSet_hundred_seven_zero_two` and `Papers.arxiv_2201_06939.sigmaPowerProgCount_hundred_seven_zero_two` in `Papers/arxiv_2201_06939/MainResults.lean` prove `sigmaPowerProgSet 100 7 0 2 = {70}` and `sigmaPowerProgCount 100 7 0 2 = 1`, alongside `sigmaPowerProgSet 100 7 1 2 = {1, 22}` and `sigmaPowerProgCount 100 7 1 2 = 2` (`sigmaPowerProgCount_hundred_seven_one_two`).

## Source & Attribution

- **Title**: *On Power Values of Sum of Divisors function in Arithmetic Progressions*
- **Author(s)**: Sai Teja Somu, Vidyanshu Mishra
- **Copyright**: Copyright © 2022 Sai Teja Somu, Vidyanshu Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06939 (`arXiv:2201.06939v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and proved Section 3 implications of `arXiv:2201.06939v2` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems (in Section 3's numerical Table 1, the $x = 100$ counts are formally evaluated while the larger empirical rows $x = 10^3, \ldots, 10^8$ are numerical data outside the theorem scope). All paper-specific declarations reside in `namespace Papers.arxiv_2201_06939`.

Following the standing convention of the paper (`main.tex`, line 85), natural numbers denote positive integers $\mathbb{N} = \{1, 2, 3, \ldots\}$ (`1 ≤ n`), $\sigma(n)$ is represented by `ArithmeticFunction.sigma 1 n`, $\Omega(h)$ by `ArithmeticFunction.cardFactors h`, the greatest prime factor $P(m)$ by `Nat.maxPrimeFac m`, and the multiplicative order of $b$ modulo $a$ by `orderOf (b : ZMod a)`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2201.06939v2`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, line 107 & Lemma 1 (`main.tex` lines 107–123): shifted-smooth primes $\pi_{a,b}(x, y)$ and lower bound via Bombieri–Vinogradov | `Papers/arxiv_2201_06939/ShiftedPrimesAP.lean` | `smoothProgPrimes`, `piProgSmooth`, `exists_piProgSmooth_rpow_ge`, `exists_piProgSmooth_rpow_ge_of_coprime` |
| Section 2, lines 124–128 & 134: maximal element order $\lambda(G)$, thresholds $s(G)$, and finite non-abelian counterexample to unmodified Lemma 2 | `Papers/arxiv_2201_06939/GroupThresholds.lean` | `maxElementOrder`, `matomakiSubseqThreshold`, `smoothProductThreshold`, `exists_nonabelian_counterexample_lemma2` |
| Section 2, Lemma 2 (`main.tex` lines 126–131): subgroup subsequence representation for finite nontrivial commutative groups | `Papers/arxiv_2201_06939/SubgroupSubsequence.lean` | `exists_nontrivial_subgroup_sublist_prod_eq`, `exists_nontrivial_subgroup_sublist_prod_eq_of_le` |
| Section 2, Lemma 3 (`main.tex` lines 133–144): nonempty $S$-smooth subset with $k$-th power product and cardinality $\equiv 1 \pmod t$ | `Papers/arxiv_2201_06939/SmoothPowerProducts.lean` | `exists_nonempty_subset_prod_eq_pow_and_card_modEq` |
| Sections 1–2, Lemma 4, Theorem 1, Corollary 1, Theorem 2 (`main.tex` lines 62, 93–100, 145–167) | `Papers/arxiv_2201_06939/MainResults.lean` | `exists_threshold_primeFactors_mem_Icc_and_sigma_eq_pow`, `exists_primeFactors_mem_Icc_and_sigma_eq_pow`, `infinite_nat_modEq_and_exists_pow_eq_sigma`, `infinite_nat_exists_pow_eq_sigma_mul_add`, `infinite_nat_modEq_one_and_exists_pow_eq_sigma`, `forall_not_or_infinite_exists_pow_eq_sigma_mul_add`, `infinite_nat_modEq_five_two_cube` |
| Section 3 (`Future prospects`, `main.tex` lines 87–89, 169–238): $N(x; a, b, k)$, open questions Q and Q1–Q5, proved implications, and $x = 100$ counts | `Papers/arxiv_2201_06939/MainResults.lean` | `sigmaPowerProgSet`, `sigmaPowerProgCount`, `ProblemQ`, `Question1`, `not_question1_iff_problemQ`, `Question2`, `Question3`, `Question4`, `not_question3_of_question4`, `Question5For`, `sigmaPowerProgCount_hundred_seven_zero_two`, `sigmaPowerProgCount_hundred_seven_one_two` |
