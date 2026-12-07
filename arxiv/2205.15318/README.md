# Extensions of $n$-ary Prime Hyperideals via an $n$-ary Multiplicative Subset in a Krasner $(m,n)$-Hyperring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2205.15318v1` (*"Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring"* by M. Anbarloei, 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical Krasner $(m,n)$-hyperring carriers in `PaperLib.Algebra.Hyperstructure.Nary`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing `arXiv:2205.15318v1` (*"Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring"* by M. Anbarloei, `main.tex`), together with the corresponding Lean 4 formulations and compiling counterexamples in `Papers/arxiv_2205_15318/ExamplesAndErrata.lean`.

### 1. Universal vs. Existential Slot Quantification in $n$-ary Primary and $S$-Primary Hyperideals

- **Source location**: `arXiv:2205.15318v1`, Section 2, Definition 2.9 (`main.tex` lines 200–203), and Section 4, Definition 4.1 (`main.tex` lines 408–410, and subsequent theorems at lines 416–430).
- **Source phrasing**:
  - Line 201 defines a proper hyperideal $I$ to be *primary* if "$g(x_1^n) \in I$ and $x_i \notin I$ implies that $g(x_1^{i-1}, 1_R, x_{i+1}^n) \in {\sqrt I}^{(m,n)}$ for some $1 \leq i \leq n$," and line 203 cites Ameri–Norouzi (2013, Theorem 4.28) that ${\sqrt I}^{(m,n)}$ is prime.
  - Line 409 defines $I$ (with $I \cap S = \varnothing$) to be *$n$-ary $S$-primary* if there exists $s \in S$ such that for all $x_1^n \in R$ with $g(x_1^n) \in I$, "$g(s, x_i, 1^{(n-2)}) \in I$ or $g(x_1^{i-1}, s, x_{i+1}^n) \in {\sqrt I}^{(m,n)}$" (without writing $\forall\, 1 \le i \le n$; compare line 468, which writes "for some $1 \leq i \leq n$").
- **Mathematical observation**: For arity $n \ge 3$, existential quantification over the slot index $i$ ("for some $1 \le i \le n$") is strictly weaker than universal quantification ("for every $1 \le i \le n$") and does not imply primeness (or $S$-primeness) of the radical:
  - In the unital commutative Krasner $(2,3)$-hyperring structure on `DiscreteHyper ℤ` (ordinary integers under binary addition and ternary multiplication $g(x_1, x_2, x_3) = x_1 x_2 x_3$), consider $I = \langle 12 \rangle$, whose radical is ${\sqrt I}^{(2,3)} = \langle 6 \rangle$ (`int23_span12_radical_eq_span6`).
  - Whenever $12 \mid x_0 x_1 x_2$, at least one factor is divisible by $3$; if neither of the other two factors is even then that factor is divisible by $12$ (so $x_i \in I$), whereas if one of the other two factors is even then the product of those two factors is divisible by $6$ (so $g(x_1^{i-1}, 1, x_{i+1}^3) \in \langle 6 \rangle = {\sqrt I}^{(2,3)}$). Hence $I = \langle 12 \rangle$ satisfies both the literal existential primary condition (`IsNaryPrimaryExist`, `int23_span12_isNaryPrimaryExist`), the strengthened existential disjunction (`IsNaryPrimaryExistStrong`, `int23_span12_isNaryPrimaryExistStrong`), and the existential $\{1\}$-primary condition (`IsNarySPrimaryExist {1}`, `int23_span12_isNarySPrimaryExist_one`).
  - However, ${\sqrt I}^{(2,3)} = \langle 6 \rangle$ is neither $3$-ary prime nor $3$-ary $\{1\}$-prime because $g(2, 3, 1) = 6 \in \langle 6 \rangle$ while $2, 3, 1 \notin \langle 6 \rangle$ (`int23_span12_radical_not_isNaryPrime`, `int23_span12_not_isNarySPrimary_one`). Notice that in the cited paper of Ameri and Norouzi (*European J. Combin.* 34 (2013), Definition 4.21), primary hyperideals are defined with universal slot quantification ("for every $1 \le i \le n$"), which makes $I$ primary iff $(R, \text{binMul})$ is primary (`isNaryPrimary_iff_binMul`).
- **Formalization**: `IsNaryPrimary` (`PrimeRadical.lean`) and `IsNarySPrimary` (`SPrimary.lean`) quantify universally over all slots `∀ i : Fin n`, under which `isNaryPrimary_iff_binMul`, `isNarySPrimary_iff_binMul`, `IsNaryPrimary.hyperidealRadical_isNaryPrime`, `isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet`, `isNarySPrimary_iff_exists_colon_isNaryPrimary`, and `IsNarySPrimary.hyperidealRadical_isNarySPrime` all hold in full generality.

### 2. Quotient Subset $\bar{S}$ in Theorem 3.14 (`main.tex` line 335)

- **Source location**: `arXiv:2205.15318v1`, Section 3, Theorem 3.14 (`main.tex` lines 334–361).
- **Source phrasing**: Line 335 writes $\bar{S} = \{f(s_1^{i-1}, J, s_{i+1}^n) \mid s_1^{i-1}, s_{i+1}^n \in S\}$ (inserting $n - 1$ elements of $S$ into the $m$-ary hyperaddition $f$), whereas the proof at line 358 uses the single-element coset witness $f(s, J, 1^{(n-2)})$ — i.e., the canonical quotient image of $s \in S$ (whose coset in $R/J$ is $f(s, J, 0^{(m-2)})$).
- **Mathematical observation**: Aside from the arity mismatch when $m \neq n$, evaluating $f(s_1^{i-1}, J, s_{i+1}^m)$ with multiple elements of $S$ adds those elements rather than projecting $S$ to $R/J$, and in general fails to be $n$-ary multiplicative in $R/J$. On the $(3,3)$-hyperring structure on `DiscreteHyper ℤ` with $J = \perp = \{0\}$, $i = 2$, and the $3$-ary multiplicative set $S = \{1\}$, the literal formula gives $\bar{S} = \{1 + 0 + 1 + J\} = \{\bar{2}\}$, which is not $3$-ary multiplicative since $\bar{2} \cdot \bar{2} \cdot \bar{2} = \bar{8} \neq \bar{2}$ (`paperQuotS_not_isNaryMultiplicative`), whereas the canonical quotient image `QuotientMN.mkHom ⊥ '' {1}` is $3$-ary multiplicative (`canonicalQuotS_isNaryMultiplicative`).
- **Formalization**: `quotient_isNarySPrime` (`SPrime.lean`) states that `QuotientMN.mapIdeal J I` is $n$-ary `(QuotientMN.mkHom J '' S)`-prime in `QuotientMN J` whenever `I` is $n$-ary $S$-prime with `J ≤ I` (with disjointness of `I/J` from `mkHom J '' S` derived automatically from `J ≤ I` and `Disjoint I S`).

### 3. Concrete Finite Hyperring Examples in Section 3 (`main.tex` lines 225–251, 411–413)

- **Example 3.2 (`main.tex` lines 225–233, 411–413)**:
  - On $R = \{0, 1, 2\}$ with the printed $3$-ary addition $f$ (ternary sign addition with $1 = +$, $2 = -$) and $3$-ary multiplication $g$ satisfying $g(1,1,1) = 1$ and $g(1,1,2) = g(1,2,2) = g(2,2,2) = 2$, $(R, f)$ is a canonical $3$-ary hypergroup and $(R, g)$ is a commutative $3$-ary semigroup (`Ex33.instCanonicalNaryHypergroup`, `Ex33.instCommNarySemigroup`), but $g$ fails to distribute over $f$: $0 \in f(1, 1, 2)$ gives $0 \in g(2, f(1, 1, 2), 1)$, whereas $f(g(2,1,1), g(2,1,1), g(2,2,1)) = f(2, 2, 2) = \{2\}$ (`Ex33.ex33_not_distributive`). Moreover, $P = \{0, 2\}$ is neither a $3$-ary subhypergroup of $(R, f)$ (`0 ∈ f(2, 2, x)` has only the solution $x = 1 \notin P$, `Ex33.ex33_pair02_not_subhypergroup`) nor disjoint from $S = \{1, 2\}$ (`Ex33.ex33_pair02_not_disjoint`).
  - Adjusting $g(1, 2, 2) = 1$ yields the $3$-ary sign hyperfield `Sign33`, which is a `UnitalCommKrasnerMNHyperring Sign33 3 3` in which $S = \{1, 2\}$ is $3$-ary multiplicative and $P = \{0\} = \perp$ is both $3$-ary $S$-prime and $3$-ary $S$-primary (`Sign33.sign33_S_isNaryMultiplicative`, `Sign33.sign33_bot_isNarySPrime`, `Sign33.sign33_bot_isNarySPrimary`, matching Example 4.2 at line 412).
- **Example 3.3 (`main.tex` lines 235–251)**:
  - On $R = \{0, 1, 2, 3\}$, $(R, \oplus, g)$ is a valid commutative Krasner $(2,4)$-hyperring (`Ex24.instCommKrasnerMNHyperring`), $S = \{2, 3\}$ is $4$-ary multiplicative (`Ex24.ex24_S_isNaryMultiplicative`), and $I = \{0\}$ is not $4$-ary prime (`Ex24.ex24_zeroIdeal_not_prime`). However, $g(x_1^4) \in \{0, 2\}$ for all inputs, so $R$ has no multiplicative scalar identity $1_R$ (`Ex24.ex24_no_one`), whereas the definition of $n$-ary $S$-prime hyperideals (line 223) evaluates $g(s, x_i, 1^{(n-2)})$. To witness strict separation between $n$-ary $S$-prime (resp. $S$-primary) and $n$-ary prime (resp. primary) hyperideals in a *unital* Krasner $(m,n)$-hyperring satisfying all standing assumptions, `ExamplesAndErrata.lean` also proves `int23_span6_isNarySPrime_not_isNaryPrime` and `int23_span12_isNarySPrimary_not_isNaryPrimary` on `DiscreteHyper ℤ` at $(2,3)$.

### 4. Minor Typographical Notes in Section 3–4 Statements and Proofs

- **Theorem 3.6 (`main.tex` line 267)**: The statement writes $g(s, I, 1^{(n-2)}) \subseteq P_i$ where the family of $n$-ary $S$-prime hyperideals is denoted $I_1^n$; `sPrime_avoidance_fin` and `sPrime_avoidance` (`SPrime.lean`) use $I_i$, matching the proof at line 270.
- **Theorem 3.7 (`main.tex` line 273)**: The statement writes $g(s, I_i, 1^{(n-1)}) \subseteq I$ ($n + 1$ arguments to the $n$-ary operation $g$); `isNarySPrime_iff_hyperidealProd` (`SPrime.lean`) uses $g(s, I_i, 1^{(n-2)}) \subseteq I$ (`NaryMul.binMul n s '' I_i ⊆ I`), matching line 276 of the proof.
- **Theorem 3.16 (`main.tex` line 396) & Theorem 4.7 (`main.tex` line 474)**: Line 396 chooses $(s_1, 1_{R_2}) \in S_1 \times S_2$ (implicitly assuming $1_{R_2} \in S_2$), and line 474 sets $u = g(u_1^{n-1}, 1)$ (implicitly assuming $1 \in S$). In `prod_isNarySPrime_iff` (`SPrime.lean`) and `hyperidealProd_isNarySPrimary` (`SPrimary.lean`), choosing an arbitrary $s_2 \in S_2$ from nonemptiness of $S_2$ and forming $s' = g(u_1, \dots, u_{n-1}, s) \in S$ directly proves the exact stated theorems without requiring $1 \in S_2$ or $1 \in S$.

## Source & Attribution

- **Title**: *Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring*
- **Author(s)**: M. Anbarloei
- **Copyright**: Copyright © 2022 M. Anbarloei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15318v1 (`arXiv:2205.15318v1`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers (`PaperLib.Algebra.Hyperstructure.Nary`)**:
  - `CanonicalNaryHypergroup H m`, `CommNarySemigroup R n`, `KrasnerMNHyperring R m n`, `CommKrasnerMNHyperring R m n`, and `UnitalCommKrasnerMNHyperring R m n` (`PaperLib/Algebra/Hyperstructure/Nary/Defs.lean`, `Basic.lean`),
  - Krasner $(m,n)$-hyperring homomorphisms `KrasnerMNHom` and subhyperrings `KrasnerMNSubhyperring` (`Morphism.lean`, `Hyperideal.lean`),
  - hyperideals `MNHyperideal R m n`, principal spans `MNHyperideal.span`, hyperideal products `MNHyperideal.hyperidealProd`, colon hyperideals `MNHyperideal.colon`, unit subsets `unitSet R n`, and $n$-ary multiplicative subsets `IsNaryMultiplicative n S` (`Hyperideal.lean`),
  - discrete $(m,n)$-hyperring instances on `DiscreteHyper R` from commutative rings as well as binary/indexed product hyperrings (`Model.lean`), and the `(2,2)` specialization bridge to `PaperLib.Algebra.Hyperstructure.KrasnerHyperring` (`Binary.lean`).
- **Statement discrepancies**: Minor statement discrepancies in the preprint (universal vs. existential slot quantification in the primary and $S$-primary definitions, typographical indices in Section 3, and concrete table details in the finite examples) are documented in `## Formalization Notes` alongside compiling counterexamples and amended formulations in `ExamplesAndErrata.lean`.

## Module Structure & Source Correspondence

All paper declarations reside inside `namespace Papers.arxiv_2205_15318` and are exported through `Papers/arxiv_2205_15318.lean`:

1. **`PrimeRadical.lean`** — *Section 2 preliminaries & prime avoidance*:
   - `IsNaryPrime`, `isNaryPrime_iff_mem`, `isNaryPrime_iff_binMul`, `IsNaryPrime.comap`: $n$-ary prime hyperideals (`main.tex` lines 185–190), elementwise characterization (Lemma 4.5 of Ameri–Norouzi), binary-product characterization, and preimage along homomorphisms.
   - `hyperidealRadical`, `mem_hyperidealRadical_iff_exists_binPow`, `mem_hyperidealRadical_iff_paper`: radical ${\sqrt I}^{(m,n)}$ as the intersection of $n$-ary prime hyperideals containing `I`, Krull's binary-power characterization via Zorn's lemma, and the prefix/iterated $n$-ary product criterion (`main.tex` lines 191–197).
   - `prime_avoidance`, `prime_avoidance_fin`: prime avoidance for finite families of $n$-ary prime hyperideals (`main.tex` line 270).
   - `IsNaryPrimary`, `isNaryPrimary_iff_binMul`, `IsNaryPrime.isNaryPrimary`, `IsNaryPrimary.hyperidealRadical_isNaryPrime`: $n$-ary primary hyperideals and primeness of ${\sqrt I}^{(m,n)}$ (`main.tex` lines 200–203).

2. **`Constructions.lean`** — *Quotients, normal quotients, and hyperrings of fractions*:
   - `cosetRel`, `cosetSetoid`, `QuotientMN`, `QuotientMN.mkHom`, `QuotientMN.mapIdeal`: quotient Krasner $(m,n)$-hyperring $R/J$ and quotient hyperideals $I/J$ (`main.tex` lines 319–333).
   - `IsNormalHyperideal`, `NormalQuotientMN`, `NormalQuotientMN.mkHom`, `NormalQuotientMN.mapIdeal`: normal hyperideals and the Mirvakili–Davvaz normal quotient $[R : I^*]$ (`main.tex` lines 363–368).
   - `fracRel`, `fracSetoid`, `LocalizationMN`, `LocalizationMN.mkHom`, `LocalizationMN.ideal`: Krasner $(m,n)$-hyperring of fractions $S^{-1}R$ and localized hyperideals $S^{-1}I$ (`main.tex` lines 304–318).

3. **`SPrime.lean`** — *Section 3: $n$-ary $S$-prime hyperideals*:
   - `IsNarySPrime`, `isNarySPrime_iff_binMul`: Definition of $n$-ary $S$-prime hyperideals (`main.tex` line 222) and binary-product characterization.
   - `isNarySPrime_iff_exists_colon_isNaryPrime`: Colon-hyperideal characterization $(I : s)$ (`main.tex` line 253).
   - `IsNarySPrime.comap_subhyperring`: Contraction $I \cap R$ along a unital subhyperring extension $R \subseteq G$ (`main.tex` line 260).
   - `sPrime_avoidance_fin`, `sPrime_avoidance`: $S$-prime avoidance (`main.tex` line 266).
   - `isNarySPrime_iff_hyperidealProd`, `isNarySPrime_singleton_one`, `isNaryPrime_iff_of_sPrime_one`: Hyperideal-product criterion and specialization to $S = \{1\}$ (`main.tex` lines 272–285).
   - `sPrime_radical_le`, `sPrime_iInf_radical_le`: Radical absorption for $J \subseteq I$ and finite intersections $\bigcap_{i=1}^n I_i$ (`main.tex` lines 286–297).
   - `IsNarySPrime.comap`: Preimage $h^{-1}(I_2)$ along a Krasner $(m,n)$-hyperring homomorphism (`main.tex` line 298).
   - `localization_isNaryPrime`, `isNarySPrime_of_localization`: Primeness of $S^{-1}I$ in $S^{-1}R$ and converse under $S^{-1}I \cap R = (I : s)$ (`main.tex` lines 305–318).
   - `quotient_isNarySPrime`, `normalQuotient_isNarySPrime`: Quotient theorems for $I/J$ in $R/J$ and $[J : I^*]$ in $[R : I^*]$ (`main.tex` lines 334–381).
   - `prodIdeal`, `prod_isNarySPrime_iff`, `pi_isNarySPrime_iff`, `pi_fin_isNarySPrime`: Binary and finite indexed product characterizations (`main.tex` lines 382–402).

4. **`SPrimary.lean`** — *Section 4: $n$-ary $S$-primary hyperideals*:
   - `IsNarySPrimary`, `isNarySPrimary_iff_binMul`, `IsNaryPrimary.isNarySPrimary`, `IsNarySPrime.isNarySPrimary`: Definition of $n$-ary $S$-primary hyperideals (`main.tex` line 408) and basic implications.
   - `isNarySPrimary_iff_isNaryPrimary_of_subset_unitSet`: Equivalence with $n$-ary primarity when $S \subseteq U(R)$ (`main.tex` line 416).
   - `isNarySPrimary_iff_exists_colon_isNaryPrimary`: Colon characterization via $(I : s)$ (`main.tex` line 419).
   - `IsNarySPrimary.hyperidealRadical_isNarySPrime`, `IsNaryPSPrimary`: $S$-primeness of ${\sqrt I}^{(m,n)}$ and associated $P$-$S$-primary hyperideals (`main.tex` lines 428–463).
   - `iInf_isNaryPSPrimary_fin`, `inf_isNaryPSPrimary`, `iInf_isNaryPSPrimary_finset`: Finite intersections of $P$-$S$-primary hyperideals (`main.tex` line 464).
   - `hyperidealProd_isNarySPrimary`: Stability of $g(I_1^{n-1}, I)$ when each $I_j$ meets $S$ (`main.tex` line 470).
   - `localization_hyperidealRadical`, `localization_isNaryPrimary`, `isNarySPrimary_of_localization`: Commutation of radicals with $S^{-1}(-)$, primarity of $S^{-1}I$, and converse (`main.tex` lines 485–501).

5. **`ExamplesAndErrata.lean`** — *Concrete finite hyperrings, separating witnesses, and formalization notes disproofs*:
   - `Ex33`, `Sign33`, `Ex24`: Concrete 3-element $(3,3)$-hyperstructures, the corrected 3-element sign hyperfield `Sign33`, and the 4-element non-unital Krasner $(2,4)$-hyperring `Ex24`.
   - `int23_span6_isNarySPrime_not_isNaryPrime`, `int23_span12_isNarySPrimary_not_isNaryPrimary`, `int23_span12_localization_witness`: Unital separating examples and joint-satisfiability witnesses on `DiscreteHyper ℤ` at `(2,3)`.
   - `int23_span12_isNaryPrimaryExistStrong`, `int23_span12_isNarySPrimaryExist_one`, `int23_span12_radical_not_isNaryPrime`, `int23_span12_not_isNarySPrimary_one`, `paperQuotS_not_isNaryMultiplicative`: Compiling counterexamples for the statement discrepancies recorded in `## Formalization Notes`.
