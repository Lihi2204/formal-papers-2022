# Formalization of `arXiv:2211.10644`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Vlad Robu, *A Generalisation of Euler's Totient Function* (`arXiv:2211.10644`, 2022).

## Summary

For a nonconstant irreducible polynomial $P \in \mathbb{Z}[X]$ of degree $d = \deg P$, the
generalized Euler totient function $\varphi_P(n)$ counts the integers $k \in \{0, 1, \dots, n - 1\}$
such that $\gcd(P(k), n) = 1$, and $\delta = \gcd_{k \ge 0} P(k)$ denotes the fixed divisor of $P$.
Letting $q$ be the proportion of automorphisms in $\mathrm{Gal}(P / \mathbb{Q})$ that fix a given
root of $P$, the main result (`theorem_2_1`) proves that there exists a constant $c > 0$
(independent of $\varepsilon$) such that for every $\varepsilon > 0$ and all sufficiently large
integers $n \ge 2$ with $\gcd(n, \delta) = 1$,
$$\varphi_P(n) \ge c \, n \, (\log \log n)^{-q d - \varepsilon}.$$

All results in the paper—including Mertens' third theorem, the classical lower bound for $\varphi(n)$,
the generalized Mertens third theorem, Dedekind's cycle-type theorem (with the standard polynomial
discriminant hypothesis and an explicit counterexample to the literal splitting-field discriminant
hypothesis in `## Formalization Notes`), Frobenius's polynomial density theorem, root-stabilizer
isotropy, the Euler-product formula for $\varphi_P(n)$, Theorem 2.1, and the Section 3 remarks—are
proved under standard Lean axioms with zero external axiomatized megatheorems.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_10644` and are re-exported by
[`Papers/arxiv_2211_10644.lean`](Papers/arxiv_2211_10644/):

- [`Defs.lean`](Papers/arxiv_2211_10644/Defs.lean): Core definitions (`phiPoly`, `polyZeroCount`, `polyRootCountMod`,
  `fixedDivisor`, `rootFixProportion`, `primeSetWithRootCount`, `primeIdealSetWithRootCount`,
  `mertensGenTerm`, `mertensGenFactor`) and basic API.
- [`Mertens.lean`](Papers/arxiv_2211_10644/Mertens.lean): Classical Mertens' third theorem (`mertens_third_theorem`),
  large-prime factor count bounds (`card_primeFactors_ge_log_le`, `card_primeFactors_gt_log_le`),
  classical totient lower bound (`totient_lower_bound_asymptotic`), generalized Mertens product
  convergence and asymptotics (`hasProd_mertensGenTerm`, `generalized_mertens_third_theorem`),
  Abel summation transfer from natural density to prime reciprocal sums
  (`tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity`,
  `tendsto_primeReciprocalSum_div_mertensSecondSum_of_hasNaturalDensity`), and subset Mertens
  logarithmic-defect lower bounds (`hasProd_subset_mertensGenTerm`,
  `prod_one_sub_div_ge_exp_defect`).
- [`GaloisDensity.lean`](Papers/arxiv_2211_10644/GaloisDensity.lean): Non-monic modular factor-degree invariance
  (`factorDegrees_monicRescale_eq`), Dedekind's theorem (`dedekind_theorem_monic`,
  `dedekind_theorem`) and splitting-field discriminant counterexample
  (`dedekind_fieldDiscr_counterexample`), Frobenius's polynomial density theorem
  (`hasNaturalDensity_factorDegreesPrimeSet_of_separable`, `frobenius_density_theorem`,
  `exists_factorization_of_mem_factorDegreesPrimeSet`), natural density of $P_k$
  (`hasNaturalDensity_primeIdealSetWithRootCount`,
  `hasNaturalDensity_primeIdealSetWithRootCount_fixedPoints`), transitivity and root-stabilizer
  isotropy (`galAction_isPretransitive_of_irreducible`, `card_stabilizer_root_eq`,
  `rootFixProportion_eq_of_roots`, `rootFixProportion_eq_inv_natDegree`), the double-counting
  identity (`sum_mul_fixCount_density_eq`), and the $q = 1$ characterizations
  (`rootFixProportion_eq_one_iff_subsingleton_gal`,
  `rootFixProportion_eq_one_iff_natDegree_eq_one`).
- [`TotientFormula.lean`](Papers/arxiv_2211_10644/TotientFormula.lean): Multiplicativity (`polyZeroCount_mul_of_coprime`,
  `phiPoly_mul_of_coprime`), prime-power formula (`phiPoly_prime_pow`), Euler-product formula
  (`phiPoly_product_formula`), three-way splitting $\Pi_1 \Pi_2 \Pi_3$
  (`phiPoly_div_eq_prod_three_parts`), and factor lower bounds (`smallPrimeProd_lower_bound`,
  `largePrimeProd_lower_bound`, `midPrimeProd_ge_pi2Prime`, `midPrimeProd_ge_mertensGenProd`).
- [`MainResult.lean`](Papers/arxiv_2211_10644/MainResult.lean): Main asymptotic lower bound (`theorem_2_1`), Section 3
  explicit-constant degree-$d$ bound (`phiPoly_lower_bound_degree_explicit`), degree-one comparison
  with $\varphi(n)$ (`phiPoly_degree_one_ge_totient`, `phiPoly_degree_one_lower_bound`), and
  intended-domain non-vacuity checks (`theorem_2_1_nonvacuous_quadratic`,
  `theorem_2_1_nonvacuous_nontrivial_fixedDivisor`).

## Scope

- One compiled statement in Section 1 (Theorem 1.2, Dedekind's theorem) requires the standard
  polynomial discriminant hypothesis $p \nmid \mathrm{disc}(f)$ (and $p \nmid \mathrm{lc}(f)$ for
  non-monic $f$) rather than $p \nmid \mathrm{disc}(K)$ alone; see `## Formalization Notes` for
  details and the verified counterexample.

## Formalization Notes

Source: Vlad Robu, *A Generalisation of Euler's Totient Function* (`arXiv:2211.10644`,
`main.tex`).

### 1. Theorem 1.2 (Dedekind's theorem, `main.tex:249–253`)

- **Compiled statement**: For an irreducible polynomial $f \in \mathbb{Z}[X]$ with splitting field
  $K$ and Galois group $G$, Theorem 1.2 states that if a prime $p$ does not divide the discriminant
  of $K$ and $f$ decomposes modulo $p$ as $f = \prod_{i=1}^t f_i$ with $\deg f_i = n_i$, then $G$
  contains a permutation that is a product of $t$ disjoint cycles of lengths $n_1, \dots, n_t$.
- **Note**: Non-divisibility of the splitting-field discriminant $\mathrm{disc}(K)$ alone
  does not prevent $f \bmod p$ from having repeated factors or from failing to mirror the cycle
  type of a Frobenius element when $p$ divides the polynomial discriminant $\mathrm{disc}(f)$.
  Specifically, for a monic irreducible polynomial $f \in \mathbb{Z}[X]$ with root $\alpha$ and
  stem field $L = \mathbb{Q}(\alpha) \subseteq K$, one has
  $\mathrm{disc}(f) = [\mathcal{O}_L : \mathbb{Z}[\alpha]]^2 \mathrm{disc}(L)$, so
  $p \mid \mathrm{disc}(f)$ can occur while $p \nmid \mathrm{disc}(K)$ whenever
  $p \mid [\mathcal{O}_L : \mathbb{Z}[\alpha]]$; for non-monic $f$, one requires both
  $p \nmid \mathrm{lc}(f)$ and $p \nmid \mathrm{disc}(f)$.
- **Verified counterexample** (`dedekind_fieldDiscr_counterexample` in
  [`GaloisDensity.lean`](Papers/arxiv_2211_10644/GaloisDensity.lean)): Consider the monic irreducible polynomial
  $$f(X) = X^4 - 8 X^2 + 36 \in \mathbb{Z}[X]$$
  and the prime $p = 3$. Its splitting field over $\mathbb{Q}$ is $K = \mathbb{Q}(\sqrt{5}, i)$
  of degree $4$, whose integral order $\mathbb{Z}[\frac{1 + \sqrt{5}}{2}, i]$ has discriminant
  $400$, so $\mathrm{disc}(K) \mid 400$ and in particular $3 \nmid \mathrm{disc}(K)$. Modulo $3$,
  $f(X) \equiv X^2 (X^2 + 1) \pmod{3}$, where $X^2 + 1$ is irreducible over $\mathbb{F}_3$, giving
  irreducible factor degrees $\{1, 1, 2\}$. However, $|G| = [K : \mathbb{Q}] = 4$ and $G$ acts
  transitively on the $4$ roots of $f$, so the stabilizer of any root is trivial; thus every
  non-identity element of $G$ has $0$ fixed points and the identity has $4$ fixed points, leaving
  no element of $G$ with cycle type $\{1, 1, 2\}$.
- **Repair formalized**: `dedekind_theorem_monic` proves the standard Dedekind theorem for monic
  $f \in \mathbb{Z}[X]$ under $p \nmid \mathrm{disc}(f)$, and `dedekind_theorem` proves the
  general case for nonconstant $f \in \mathbb{Z}[X]$ under $p \nmid \mathrm{lc}(f)$ and
  $p \nmid \mathrm{disc}(f)$. This discrepancy does not affect the proof of Theorem 2.1, which uses
  Frobenius's density theorem (`frobenius_density_theorem`) rather than a specific prime in
  Dedekind's theorem.

## Source & Attribution

- **Title**: *A Generalisation of Euler Totient Function*
- **Author(s)**: Vlad Robu
- **Copyright**: Copyright © 2022 Vlad Robu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10644v1 (`arXiv:2211.10644v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
