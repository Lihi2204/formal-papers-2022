# Formalization of *The work of James Maynard* (`arXiv:2207.03463v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kannan Soundararajan's International Congress of Mathematicians 2022 Fields
Medal laudatio surveying the mathematical work of James Maynard on prime clusters, restricted
decimal digits of primes, and the Duffin–Schaeffer conjecture in metric Diophantine approximation.

## Formalization Notes

1. **Missing summation index $m$ in the exponential-sum definition of $M(\alpha)$ (`Laudatio.tex`,
   lines 167–170, `arXiv:2207.03463v1`)**:
   - **Compiled source text**: In the subsection *The circle method*, after displaying the prime
     counting identity
     $$\sum_{\substack{p \le N \\ p \in \mathcal{M}}} 1 = \int_0^1 S(\alpha)\, M(-\alpha)\, d\alpha,$$
     where $\mathcal{M}$ denotes the set of natural numbers with no digit $7$ in their decimal
     expansion and $S(\alpha) = \sum_{p \le N} e^{2\pi i p \alpha}$ is defined in equation `(3)`
     (line 155), line 170 writes
     $$M(\alpha) = \sum_{m \le N,\, m \in \mathcal{M}} e^{2\pi i \alpha}$$
     without the factor $m$ in the complex exponential phase.
   - **Discrepancy and Lean counterexample**: Under the literal unindexed summand $e^{2\pi i
     \alpha}$, every term in $S(\alpha)\, M(-\alpha)$ has frequency $(p - 1)\alpha$ with $p \ge 2$
     prime, so $p - 1 \neq 0$ and $\int_0^1 S(\alpha)\, M(-\alpha)\, d\alpha = 0$ for every
     $N \in \mathbb{N}$ (`Papers.arxiv_2207_03463.integral_primeExpSum_mul_literalUnindexedExpSum_eq_zero`
     and `Papers.arxiv_2207_03463.integral_primeExpSum_mul_literalUnindexedExpSumIic_eq_zero` in
     `Papers/arxiv_2207_03463/CircleMethodDigits.lean`). At $N = 2$, the prime $2$ belongs to
     $\mathcal{M}$, so the left-hand prime count equals $1 \neq 0$ under both summation conventions
     $1 \le m \le N$ and $0 \le m \le N$
     (`Papers.arxiv_2207_03463.literal_unindexed_noSevenSet_counterexample_two` and
     `Papers.arxiv_2207_03463.literal_unindexed_noSevenSet_counterexample_two_Iic`).
   - **Formalized statement**: Defining $M(\alpha) = \sum_{m \le N,\, m \in \mathcal{M}}
     e^{2\pi i m \alpha}$ (`Papers.arxiv_2207_03463.subsetExpSum` and
     `Papers.arxiv_2207_03463.subsetExpSumIic`, consistent with $S(\alpha)$ in equation `(3)` and
     the $L^1$-bound $\int_0^1 |M(\alpha)|\, d\alpha \ll N^{0.32}$ on line 172) yields the exact
     orthogonality identity for all $N \in \mathbb{N}$
     (`Papers.arxiv_2207_03463.prime_subset_circle_method_identity`,
     `Papers.arxiv_2207_03463.prime_noSevenSet_circle_method_identity`, and
     `Papers.arxiv_2207_03463.prime_noSevenSet_circle_method_identity_Iic`).

## Source & Attribution

- **Title**: *The work of James Maynard*
- **Author(s)**: Kannan Soundararajan
- **Copyright**: Copyright © 2022 Kannan Soundararajan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03463 (`arXiv:2207.03463v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All paper-specific declarations reside under `namespace Papers.arxiv_2207_03463` across the four
modules under `Papers/arxiv_2207_03463/` (`SingularSeries.lean`, `CircleMethodDigits.lean`,
`PrimeGaps.lean`, and `DuffinSchaeffer.lean`), covering the four numbered theorems of `Laudatio.tex`
(Theorems 1–4 and Gallagher's zero–one law) together with every self-contained definition, identity,
measure bound, and sieve argument derived in the article.

### Self-Contained Analytic and Sieve Arguments

- **Hardy–Littlewood singular series and admissibility (`SingularSeries.lean`)**: residue occupancy
  counts $\nu(\mathcal{H}, p)$ modulo $p$ for finite subsets $\mathcal{H} \subset \mathbb{Z}$, exact
  value $\nu(\mathcal{H}, p) = |\mathcal{H}|$ for primes $p > \max_{h_1, h_2 \in \mathcal{H}}
  |h_1 - h_j|$, quadratic $O(p^{-2})$ tail bounds and unconditional absolute convergence of the
  infinite Euler product $\mathfrak{S}(\mathcal{H}) = \prod_p (1 - \nu(\mathcal{H}, p)/p)
  (1 - 1/p)^{-|\mathcal{H}|}$, nonnegativity and the admissibility dichotomy
  $\mathfrak{S}(\mathcal{H}) > 0 \iff \forall p\text{ prime},\,\nu(\mathcal{H}, p) < p$, explicit
  factorization $\mathfrak{S}(\{0, 2\}) = 2 \prod_{p \ge 3} (1 - 2/p)(1 - 1/p)^{-2} > 0$,
  admissibility of $\{k!, 2 \cdot k!, \dots, k \cdot k!\}$, and finiteness of simultaneous prime
  translates whenever $\mathfrak{S}(\mathcal{H}) = 0$ (with exact evaluations on $\{0, 1\}$ and
  $\{0, 2, 4\}$).
- **Circle-method Fourier identities and missing-digit thin sets (`CircleMethodDigits.lean`)**:
  Fourier orthogonality identity $r(N) = \int_0^1 S(\alpha)^2 e^{-2\pi i N \alpha}\,d\alpha$ for
  ordered binary Goldbach representations, Fourier prime-counting identity
  $\sum_{p \le N,\, p \in \mathcal{M}} 1 = \int_0^1 S(\alpha) M(-\alpha)\,d\alpha$ (see
  `## Formalization Notes` for the typographical omission of $m$ in the printed summand of $M(\alpha)$), exact
  count $9^k$ of integers below $10^k$ omitting the digit $7$, global thin-set bound
  $9 N^{\log 9 / \log 10}$ with $0.045 < 1 - \log 9 / \log 10 < 0.046$ and $0.32 < (\log 9 /
  \log 10)/2$, general base-$b$ missing-digit bounds, and equivalence between primes omitting $0$ in
  base $2$ and Mersenne primes $2^k - 1$ ($k \ge 2$).
- **Sieve weights and first-moment prime cluster deductions (`PrimeGaps.lean`)**: Selberg,
  Goldston–Pintz–Yıldırım, and multidimensional Maynard–Tao sieve weights, pointwise nonnegativity,
  and the first-moment pigeonhole implication from per-coordinate weight inequalities on $[x, 2x]$
  to the existence of $2$-prime and $m$-prime clusters in $n + \mathcal{H}$.
- **Dirichlet approximation and convergent Duffin–Schaeffer (`DuffinSchaeffer.lean`)**: equivalence
  of $\alpha \in \mathcal{A}(\psi) = \bigcap_{Q=1}^\infty \bigcup_{q=Q}^\infty \mathcal{A}_q(\psi)$
  with infinitely many reduced rational approximations $|\alpha - a/q| \le \psi(q)$, Dirichlet's
  theorem on $[0, 1)$ and $\mathrm{vol}(\mathcal{A}(q \mapsto 1/q^2)) = 1$, the level measure bound
  $\mathrm{vol}(\mathcal{A}_q(\psi)) \le 2 \varphi(q) \psi(q)$ with exact equality for
  $0 \le \psi(q) \le 1/(2q)$, tail measure decay and $\mathrm{vol}(\mathcal{A}(\psi)) = 0$ when
  $\sum_{q=1}^\infty \varphi(q)\psi(q) < \infty$, and non-monotonic divergence of the
  prime-supported function $\psi(q) = \mathbf{1}_{q\text{ prime}} / q^2$.

### Survey Boundaries

Passing historical references and open problems mentioned in the narrative background of
`Laudatio.tex` (such as incomplete norm forms, short-interval ternary Goldbach, quantitative large
prime-gap bounds of Erdős–Rankin and Ford–Green–Konyagin–Maynard–Tao, difference-set limit-point
results of Banks–Freiberg–Maynard and Merikoski, Roth's theorem, Landau's four problems, the
Riemann Hypothesis, the Hardy–Littlewood prime $k$-tuples asymptotic, and Cramér–Gallagher Poisson
spacing predictions) provide expository context rather than formal theorem statements of the
article and are not formalized as standalone claims here.

## Axioms

Kernel-checked axiom auditing (`lake exe axioms --root Papers`) verifies that all 324 declarations
across the four modules depend only on Lean's three standard foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) together with **one** canonical `PaperLib` `@[megatheorem]`
declaration:

- `Nat.maynard_infinite_primes_omitting_decimal_digit` (from
  `PaperLib.NumberTheory.RestrictedDigits.Maynard`, formalizing J. Maynard, *Primes with restricted
  digits*, *Invent. Math.* **217** (2019), no. 1, 127–218, Theorem 1.1): used for Theorem 2 and its
  general decimal-digit omission corollaries in `Papers/arxiv_2207_03463/CircleMethodDigits.lean`
  (`maynard_infinite_primes_no_digit_seven`, `maynard_infinite_primes_omitting_decimal_digit`,
  `exists_prime_ge_no_digit_seven`, `exists_prime_ge_omitting_decimal_digit`, and
  `infinite_primes_in_noSevenSet`).

All other main theorems — including Theorem 1 (`maynard_bounded_intervals_many_primes`), Theorem 3
(`maynard_admissible_tuple_prime_clusters`, `maynard_admissible_tuple_prime_clusters_int`), Theorem
4 (`koukoulopoulos_maynard_theorem`, `koukoulopoulos_maynard_duffinSchaefferSet`,
`koukoulopoulos_maynard_nnreal`), Gallagher's zero–one law (`gallagher_zero_one_law`), and all
self-contained background results across `SingularSeries.lean`, `CircleMethodDigits.lean`,
`PrimeGaps.lean`, and `DuffinSchaeffer.lean` — are proved unconditionally under standard Lean axioms
only (`propext`, `Classical.choice`, `Quot.sound`), building on `PaperLib`'s unconditional proofs of
`Nat.maynard_tao_admissible_prime_clusters` and
`PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer`.

## Section-to-Module Mapping

| Source section (`Laudatio.tex`, `arXiv:2207.03463v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Opening headline Theorem 1 (lines 99–100) & *Gaps between primes* (lines 179–252, displays `(5)`–`(6)`, Theorem 3) | `Papers/arxiv_2207_03463/PrimeGaps.lean` | `maynard_bounded_intervals_many_primes`, `maynard_admissible_tuple_prime_clusters`, `selbergSieveWeight`, `gpySieveWeight`, `maynardTaoSieveWeight`, `weighted_sum_tuplePrimeCount_gt`, `exists_many_primes_of_weighted_sum_gt`, `zero_clusterPt_normalizedPrimeGap` |
| Opening headline Theorem 2 (lines 103–104) & *The circle method* (lines 152–175, display `(3)`) | `Papers/arxiv_2207_03463/CircleMethodDigits.lean` | `maynard_infinite_primes_no_digit_seven`, `maynard_infinite_primes_omitting_decimal_digit`, `goldbach_circle_method_identity`, `card_noSevenSet_lt_ten_pow`, `noSeven_saving_exponent_bounds`, `prime_noSevenSet_circle_method_identity`, `prime_omits_binary_zero_iff_mersenne` |
| *Background* & singular series (lines 118–141, display `(2)`, and line 189) | `Papers/arxiv_2207_03463/SingularSeries.lean` | `residueOccupancy`, `singularSeries`, `summable_norm_singularSeriesLocalFactor_sub_one`, `singularSeries_pos_iff`, `singularSeries_zero_two_eq`, `factorialTuple`, `singularSeries_factorialTuple_pos`, `finite_int_all_primeSet_of_singularSeries_eq_zero` |
| *The Duffin–Schaeffer conjecture* (lines 262–285, Theorem 4) | `Papers/arxiv_2207_03463/DuffinSchaeffer.lean` | `duffinSchaefferLevelSet`, `duffinSchaefferSet`, `dirichlet_irrational_mem_duffinSchaefferSet_inv_sq`, `volume_duffinSchaefferLevelSet_eq_of_le_one_div_two_mul`, `volume_duffinSchaefferSet_eq_zero_of_summable`, `koukoulopoulos_maynard_theorem`, `gallagher_zero_one_law`, `primeSupportedApprox` |
