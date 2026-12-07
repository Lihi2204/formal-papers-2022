# Stability of Binomials over Finite Fields (`arXiv:2212.10518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Ayad, Boualem Benseba, and Mohamed Madi, *"Stability of binomials
over finite fields"* (`arXiv:2212.10518v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2212.10518v1`), together with their Lean 4
counterexamples on canonical finite-field carriers and their amended statements in
`namespace Papers.arxiv_2212_10518`.

---

### 1. Section 2, Lemma 2.3(3) (`main.tex` lines 214--219, `arXiv:2212.10518v1`)

#### Source statement
Let $K = \mathbb{F}_q$ and $F = \mathbb{F}_{q^\delta}$ ($\delta \ge 1$). For a prime $l$, line 214
defines $\Phi_l : F^\star \to K^\star$ by $\Phi_l(x) = x^l$, states that $\Phi_l$ is bijective if
$l \nmid q - 1$, states that if $l \mid q - 1$ then $\ker(\Phi_l) = \{x \in F^\star : x^l = 1\}$ has
order $l$ and $F^\star / \ker(\Phi_l)$ is isomorphic to $K^{\star l}$, and concludes that for any
$a \in F^\star$, $a$ is an $l$-th power in $F^\star$ if and only if $N_{F / K}(a)$ is an $l$-th
power in $K^\star$.

#### Discrepancies for $\delta > 1$
1. **Codomain of $x \mapsto x^l$**: For $\delta > 1$, $x^l$ need not belong to $K^\star$; for
   instance, on $K = \mathbb{F}_3$ (`ZMod 3`), $F = \mathbb{F}_9$ (`GaloisField 3 2`), and $l = 5$,
   $5 \nmid 3 - 1$ yet $(F^\star)^5 = F^\star \not\subseteq K^\star$.
2. **Bijectivity criterion**: On $F^\star$, $\Phi_l(x) = x^l$ is bijective if and only if
   $l \nmid q^\delta - 1$, whereas $l \nmid q - 1$ only guarantees bijectivity of its restriction to
   $K^\star$; on $K = \mathbb{F}_2$, $F = \mathbb{F}_4$ (`GaloisField 2 2`), and $l = 3$,
   $3 \nmid 2 - 1 = 1$, yet $\Phi_3(x) = x^3 = 1$ on $\mathbb{F}_4^\star$ is not injective.
3. **Quotient order**: When $l \mid q - 1$, $F^\star / \ker(\Phi_l)$ is canonically isomorphic to
   $(F^\star)^l$ of cardinality $(q^\delta - 1) / l$, which differs from $(K^\star)^l$ of
   cardinality $(q - 1) / l$ whenever $\delta > 1$ (e.g. $4 \neq 1$ at $K = \mathbb{F}_3$,
   $F = \mathbb{F}_9$, $l = 2$).
4. **Implicit $l \mid q - 1$ hypothesis on the norm-power equivalence**: On $K = \mathbb{F}_2$
   (`ZMod 2`), $F = \mathbb{F}_4$ (`GaloisField 2 2`), and $l = 3$, any generator $a$ of
   $\mathbb{F}_4^\star$ is not a cube in $\mathbb{F}_4^\star$ (since cubes in $\mathbb{F}_4^\star$
   equal $1$), whereas $N_{\mathbb{F}_4 / \mathbb{F}_2}(a) = 1 = 1^3 \in (\mathbb{F}_2^\star)^3$.
   Under the divisibility condition $l \mid |K| - 1$ from the preceding sentence, the equivalence
   $a \in (F^\star)^l \leftrightarrow N_{F / K}(a) \in (K^\star)^l$ holds for all $\delta \ge 1$
   (and all downstream applications in Section 4 satisfy $l \mid |K| - 1$ via Corollary 3.6(1)).

#### Lean counterexamples and amended theorems (`FiniteFieldPowers.lean`)
* Counterexamples:
  - `Papers.arxiv_2212_10518.exists_pow_five_notMem_range_algebraMap_galoisField_three_two`
  - `Papers.arxiv_2212_10518.not_injective_powMonoidHom_three_galoisField_two_two`
  - `Papers.arxiv_2212_10518.natCard_quotient_ker_two_ne_range_galoisField_three_two`
  - `Papers.arxiv_2212_10518.exists_not_cube_and_norm_cube_galoisField_two_two`
* Amended statements:
  - `Papers.arxiv_2212_10518.bijective_powMonoidHom_units_iff`
  - `Papers.arxiv_2212_10518.nonempty_quotient_ker_powMonoidHom_mulEquiv_range`
  - `Papers.arxiv_2212_10518.natCard_quotient_ker_powMonoidHom_eq_div`
  - `Papers.arxiv_2212_10518.exists_units_pow_eq_iff_norm_of_dvd`
  - `Papers.arxiv_2212_10518.exists_pow_eq_iff_norm_of_dvd`

---

### 2. Section 3, Corollary 3.6(8) and Post-Proof Remark (`main.tex` lines 343 & 373, `arXiv:2212.10518v1`)

#### Source statements
1. **Corollary 3.6(8) (line 343)**: Let $d_1, d_2 \ge 2$ with $\gcd(d_1, d_2) = 1$ and
   $4 \nmid d_1, d_2$, and let $f_1(x) = x^{d_1} - a_1$, $f_2(x) = x^{d_2} - a_2$, and
   $f(x) = x^{d_1 d_1} - a_1^{d_2} a_2^{d_1} \in \mathbb{F}_q[x]$. Then $f(x)$ is irreducible over
   $\mathbb{F}_q$ if and only if $f_1(x)$ and $f_2(x)$ are irreducible over $\mathbb{F}_q$.
2. **Post-Corollary 3.6 remark (line 373)**: *"Notice that the assumptions in $1.$ of Corollary 3.6
   hold if $\gcd(d, q - 1) = 1$."*

#### Discrepancies
1. In Corollary 3.6(8), the exponent $d_1 d_1$ is a typographical slip for $d_1 d_2$ (as confirmed
   by the proof on line 367, which splits prime divisors $l \mid d_1 d_2$ into $l \mid d_1$ or
   $l \mid d_2$). With the literal exponent $d_1^2$, over $\mathbb{F}_7$ (`ZMod 7`) at $d_1 = 3$,
   $d_2 = 2$, $a_1 = 2$, and $a_2 = 1$, $x^9 - 2^2 \cdot 1^3 = x^9 - 4$ is irreducible over
   $\mathbb{F}_7$ while $f_2(x) = x^2 - 1$ is reducible over $\mathbb{F}_7$.
2. In Corollary 3.6(1), the assumption is that $x^d - a$ ($d \ge 2$) is irreducible over
   $\mathbb{F}_q$ and the conclusion is that every prime divisor $l \mid d$ divides $q - 1$. Thus
   when $\gcd(d, q - 1) = 1$ and $d \ge 2$, $x^d - a$ can never be irreducible over $\mathbb{F}_q$
   for any $a \in \mathbb{F}_q$ (witnessed at $q = 5, d = 3, a = 2$, where $\gcd(3, 4) = 1$ and
   $x^3 - 2 = (x - 3)(x^2 + 3x + 4)$ over $\mathbb{F}_5$).

#### Lean counterexamples and amended theorems (`Irreducibility.lean`)
* Counterexamples:
  - `Papers.arxiv_2212_10518.exists_irreducible_X_pow_mul_self_and_not_irreducible`
  - `Papers.arxiv_2212_10518.exists_coprime_card_sub_one_and_not_irreducible`
* Amended statements:
  - `Papers.arxiv_2212_10518.irreducible_X_pow_mul_sub_C_mul_iff`
  - `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_coprime_card_sub_one`

---

### 3. Section 4, Proposition 4.9 (`main.tex` lines 554--556, `arXiv:2212.10518v1`)

#### Source statement
Let $g(x) = b x^d - c \in \mathbb{F}_q[x]$ with $b, c \neq 0$. Suppose that every prime factor of
$d$ divides $q - 1$. Then there exist $a, \lambda \in \mathbb{F}_q^\star$ such that
$g(x) = (u^{-1} \circ f \circ u)(x)$, where $u(x) = \lambda x$ and $f(x) = x^d - a$; moreover,
$g(x)$ is stable over $\mathbb{F}_q$ if and only if $f(x)$ is.

#### Note
As noted in the paper's proof on line 556, the identity
$b x^d - c = \lambda^{-1}((\lambda x)^d - a) = \lambda^{d - 1} x^d - a \lambda^{-1}$ is equivalent
to $b = \lambda^{d - 1}$ and $c = a \lambda^{-1}$. The proof then writes: *"Since
$\gcd(d - 1, q - 1) = 1$, then the first equation determines $\lambda$."* However, every prime
factor of $d$ dividing $q - 1$ only implies $\gcd(d, d - 1) = 1$, not $\gcd(d - 1, q - 1) = 1$. For
example, over $\mathbb{F}_7$ (`ZMod 7`, $q - 1 = 6$) with $d = 3$ (whose unique prime factor $3$
divides $6$, with $4 \nmid 3$), $d - 1 = 2$ satisfies $\gcd(2, 6) = 2 \neq 1$, and for $b = 3$,
$c = 1$, $3$ is not a square in $\mathbb{F}_7^\star$ ($\{u^2: u \in \mathbb{F}_7^\star\} =
\{1, 2, 4\}$), so no $a, \lambda \in \mathbb{F}_7^\star$ conjugate $3 x^3 - 1$ to a monic binomial
$x^3 - a$ via $x \mapsto \lambda x$.

#### Lean counterexample and amended theorems (`StabilityBounds.lean`)
* Counterexample:
  - `Papers.arxiv_2212_10518.exists_nonmonic_binomial_not_conjugate_zmod_seven`
* Amended statements:
  - `Papers.arxiv_2212_10518.exists_linear_conj_X_pow_sub_C_iff` (exact necessary and sufficient
    condition $b \in (F^\star)^{d - 1}$, together with equivalence of dynamical stability whenever
    the conjugation holds)
  - `Papers.arxiv_2212_10518.exists_linear_conj_X_pow_sub_C_of_coprime` (unconditional existence
    for all $b, c \in F^\star$ under $\gcd(d - 1, |F| - 1) = 1$)

## Source & Attribution

- **Title**: *Stability of binomials over finite fields*
- **Author(s)**: Mohamed Ayad, Boualem Benseba, Mohamed Madi
- **Copyright**: Copyright © 2022 Mohamed Ayad, Boualem Benseba, Mohamed Madi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10518 (`arXiv:2212.10518v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, lemmas, propositions, theorems, corollaries, mathematical remarks, and inline
examples from `main.tex` (`arXiv:2212.10518v1`) are formalized in
`namespace Papers.arxiv_2212_10518` under standard Lean axioms, with zero custom axioms or
megatheorems.

- **Shared carriers**: Polynomial composition iteration (`Polynomial.polyIterate`), irreducible
  factor counts (`Polynomial.irredFactorCount`), and Odoni dynamical stability
  (`Polynomial.IsDynamicallyStable`, defined in
  `PaperLib/Dynamics/Polynomial/DynamicalStability.lean`), together with Capelli's binomial
  irreducibility theorem (`TauCeti.FieldTheory.Kummer.Capelli`), cyclic power homomorphisms
  (`TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom`), `AdjoinRoot` extensions and field
  norms (`PaperLib.FieldTheory.Minpoly.Charpoly`), finite fields (`ZMod p`, `GaloisField p n`),
  and Mersenne primes (`Nat.IsMersennePrime` in
  `PaperLib/NumberTheory/Diophantine/ConsecutivePowers.lean`).
- **Precomputed table note**: The multi-page reference table at the end of Section 4 (`main.tex`
  lines 665--1125, listing computer-enumerated orbit prefixes for $3 \le q \le 27$, $2 \le d \le
  10$) is represented by the concrete benchmarks discussed in the text: $X^2 - 12 \in
  \mathbb{F}_{19}[X]$ (Section 1, line 121), the two $\mathbb{F}_7$ sharpness examples of Remark
  4.6, and Example 4.10(1)--(4) over $\mathbb{F}_3$, $\mathbb{F}_5$, and $\mathbb{F}_9$.
- **Statement discrepancies**: Minor statement discrepancies in Lemma 2.3(3) ($\delta > 1$),
  Corollary 3.6(8) and line 373, and Proposition 4.9 are documented with Lean counterexamples and
  sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2212.10518v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| General Odoni polynomial stability & Eisenstein iteration | `PaperLib/Dynamics/Polynomial/DynamicalStability.lean` | `Polynomial.IsDynamicallyStable`, `Polynomial.IsDynamicallyStable.of_map`, `Polynomial.isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff`, `Polynomial.IsEisensteinAt.polyIterate`, `Polynomial.IsEisensteinAt.isDynamicallyStable_map_fractionRing` |
| Section 2: Preliminary results (Lemmas 2.1--2.4) | `Papers/arxiv_2212_10518/FiniteFieldPowers.lean` | `exists_units_pow_eq_iff_of_finrank_mod_eq_one`, `exists_pow_eq_iff_of_finrank_mod_eq_one`, `isSquare_iff_pow_natCard_sub_one_div_two`, `isSquare_neg_one_iff_even_finrank_or_odd_and_mod_four`, `norm_surjective_and_unitsMap_norm_surjective`, `zpowers_unitsMap_norm_eq_top`, `exists_pow_eq_iff_norm_of_dvd`, `isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff` |
| Section 3: Irreducibility of binomials (Example 3.1, Lemmas 3.2--3.4, Prop. 3.5, Cor. 3.6) | `Papers/arxiv_2212_10518/Irreducibility.lean` | `not_irreducible_X_pow_sub_C_of_char_dvd`, `irreducible_comp_iff_of_aeval_eq_zero`, `irreducible_X_pow_sub_C_iff_forall_prime`, `irreducible_X_pow_sub_C_iff_orderOf`, `prime_dvd_orderOf_and_not_dvd_div_iff`, `prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C`, `dvd_card_pow_sub_one_of_irreducible_X_pow_sub_C`, `irreducible_X_pow_sub_C_iff_X_pow_add_C`, `irreducible_X_pow_sub_C_iff_X_pow_sub_C_pow`, `irreducible_X_pow_sub_C_iff_mul_pow_primeFactors_prod`, `irreducible_X_pow_mul_sub_C_mul_iff` |
| Section 1 (Theorem A) & Section 4 ($P_n(x)$, Remark 4.8, Lemma 4.1, Theorems 4.2--4.3) | `Papers/arxiv_2212_10518/OrbitCriterion.lean` | `binomialOrbitPoly`, `binomialOrbit`, `eval_zero_polyIterate_X_pow_sub_C`, `exists_prime_dvd_and_units_pow_eq_binomialOrbit`, `not_irreducible_polyIterate_of_pow_eq_binomialOrbit`, `firstRepeatStart`, `firstRepeatEnd`, `image_binomialOrbit_Ici_eq_Icc`, `isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd`, `isDynamicallyStable_X_pow_sub_C_iff_of_minimal_repeat`, `firstPowerIndex`, `not_irreducible_at_firstPowerIndex` |
| Section 1 ($r_0$ bound) & Section 4 (Cor. 4.4, Thm. 4.5, Rem. 4.6, Cor. 4.7, Prop. 4.9) | `Papers/arxiv_2212_10518/StabilityBounds.lean` | `isDynamicallyStable_map_X_pow_sub_C_iff_of_finrank_mod_eq_one`, `firstRepeatEnd_le_card_sub_one_div_gcd_add_two`, `isDynamicallyStable_X_pow_sub_C_of_irreducible_le`, `first_reducible_iterate_le_card_sub_one_div_gcd_add_one`, `firstRepeatEnd_two_neg_two_zmod_seven`, `firstRepeatEnd_three_two_zmod_seven`, `isDynamicallyStable_X_pow_sub_C_iff_add_of_odd`, `not_irreducible_C_mul_X_pow_sub_C_of_not_dvd`, `exists_linear_conj_X_pow_sub_C_iff` |
| Section 1 ($\mathbb{F}_{19}$ benchmark) & Section 4 (Example 4.10, Theorem 4.11) | `Papers/arxiv_2212_10518/MersenneCriterion.lean` | `isDynamicallyStable_X_sq_add_one_zmod_three`, `isDynamicallyStable_X_sq_sub_two_zmod_five`, `not_isDynamicallyStable_X_sq_add_two_zmod_five`, `exists_sq_eq_neg_one_and_not_stable_galoisField_three_two`, `irreducible_le_five_and_not_irreducible_six_zmod_nineteen`, `irreducible_X_pow_card_sub_one_sub_C_iff_zpowers_eq_top`, `tfae_isDynamicallyStable_X_pow_card_sub_one_of_card_eq_two_pow`, `tfae_isDynamicallyStable_galoisField_two` |
| Root re-export | `Papers/arxiv_2212_10518.lean` | Re-exports all five modules under `Papers.arxiv_2212_10518` |
