# The Average of Some Irreducible Character Degrees (`arXiv:2203.12704v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ramadan Elsharif** and **Mark L. Lewis**, *The Average of Some
Irreducible Character Degrees*, [`arXiv:2203.12704v1`](https://arxiv.org/abs/2203.12704v1).

## Formalization Notes

### 1. Missing $C_{121}$ Exception on $\mathbb{F}_{3^5}$ in Lemma 3.2 and Theorem 5.1(7)

* **Source location**: Ramadan Elsharif and Mark L. Lewis, *The Average of Some Irreducible
  Character Degrees*, `arXiv:2203.12704v1` (`The_Average_of_Some_Irreducible_Character_Degrees.tex`),
  Section 3, **Lemma 3.2** (line 258) and Section 5, **Theorem 5.1(7)** (line 545).
* **Note**:
  * Lemma 3.2 states that if $H$ is a nontrivial abelian group acting faithfully on an irreducible
    module $V$ of characteristic $3$, $G = HV$ has odd order, and $k \le \mathbb{C}$ contains a
    primitive $3$rd root of unity, then $\mathrm{acd}_k(G) \ge 182 / 61$ except when $A^k(H) = 1$
    and $|H| = 13$ (in which case $\mathrm{acd}_k(G) \ge 13 / 5$).
  * Theorem 5.1(7) correspondingly asserts that if $G$ has odd order, $p = 3$, $k$ contains a
    primitive $3$rd root of unity and does not contain a primitive $13$th root of unity, and
    $\mathrm{acd}_{k,3'}(G) < 182 / 61$, then $G$ has a normal $3$-complement.
  * In the proof of Lemma 3.2 (line 271), the case $|H| = 11$ is checked against $|V| \ge 3^5$,
    giving $11(11 + 242)/(11^2 + 242) = 23/3 > 81/17 > 182/61$ (where $81/17$ is the paper's loose
    lower bound). However, $3^5 - 1 = 242 = 2 \cdot 121$,
    so the multiplicative subgroup $H \cong C_{121} \le \mathbb{F}_{3^5}^\times$ also acts
    faithfully and irreducibly on $V \cong \mathbb{F}_{3^5}$ ($|V| = 243$), forming a Frobenius
    group $G = V \rtimes H$ of odd order $29403$ with no normal $3$-complement. Whenever $k$
    contains primitive $121$st roots of unity (e.g., $k = \mathbb{C}$ for Lemma 3.2, or
    $k = \mathbb{Q}(\zeta_{363})$ with $363 = 3 \cdot 121$ for Theorem 5.1(7)), we have
    $A^k(H) = 1$, $|H| = 121 \ne 13$, $k$ contains no primitive $13$th root of unity when
    $k = \mathbb{Q}(\zeta_{363})$, and
    $$\mathrm{acd}_k(G) = \mathrm{acd}_{k,3'}(G) = \frac{121(121 + 242)}{121^2 + 242}
    = \frac{121}{41} \approx 2.9512 < \frac{182}{61} \approx 2.9836.$$
    (For all other odd divisors $|H| \mid 3^a - 1$ with $a \ge 1$ and $A^k(H) = 1$, one checks that
    $|H| = 13$ gives $13/5$, $|H| = 121$ gives $121/41$, and every other odd admissible pair
    $(|H|, 3^a)$ satisfies $|H|(|H| + 3^a - 1)/(|H|^2 + 3^a - 1) > 182/61$, with equality at
    $a = 6$, $|H| = 364$ if $|H|$ were allowed to be even.)
* **Formalized counterexamples**:
  * `Papers.arxiv_2203_12704.erratum_lem3_2_counterexample_C121` in
    `Papers/arxiv_2203_12704/AbelianComplements.lean` constructs $G = \mathbb{F}_{3^5} \rtimes C_{121}$
    over $k = \mathbb{C}$ and proves $A^k(H) = 1$, $|H| = 121$, and
    $\mathrm{acd}_{\mathbb{C}}(G) = 121 / 41 < 182 / 61$.
  * `Papers.arxiv_2203_12704.erratum_thm5_1_7_counterexample_Q363` in
    `Papers/arxiv_2203_12704/MainTheorem.lean` pairs the same group $G$ with
    $k = \mathbb{Q}(\zeta_{363})$ and proves that $k$ contains a primitive $3$rd root of unity
    and no primitive $13$th root of unity, $\mathrm{acd}_{k,3'}(G) = 121 / 41 < 182 / 61$, and
    `¬ HasNormalPComplement 3 G`.
* **Sharp amended statements**:
  * `Papers.arxiv_2203_12704.abelian_complement_p3_acdSubfield_ge` in
    `Papers/arxiv_2203_12704/AbelianComplements.lean` proves $\mathrm{acd}_k(G) \ge 182 / 61$
    whenever $\neg (A^k(H) = 1 \wedge (|H| = 13 \vee |H| = 121))$, and $\mathrm{acd}_k(G) \ge 13 / 5$
    unconditionally.
  * `Papers.arxiv_2203_12704.hasNormalPComplement_of_acdSubfieldPPrime_lt` in
    `Papers/arxiv_2203_12704/MainTheorem.lean` repairs Theorem 5.1(7) by adding the hypothesis
    that $k$ also contains no primitive $121$st root of unity.

## Axioms

Alongside the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), the inductive
solvability step in Theorem 5.1 (`hasNormalPComplement_of_acdSubfieldPPrime_lt`, and hence
Theorem 1.1 `hasNormalPComplement_of_acd_lt`) uses the Feit–Thompson Odd Order Theorem
`Group.isSolvable_of_odd_natCard` imported from `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`,
which in `PaperLib` is derived from the Classification of Finite Simple Groups megatheorem
`PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (as tracked in
`status.axioms` in `formalization.yaml`). All other modules—including both constructive $C_{121}$
counterexamples and Section 5 Examples 1–3—depend only on the standard Lean axioms.

## Source & Attribution

- **Title**: *The Average of Some Irreducible Character Degrees*
- **Author(s)**: Ramadan Elsharif, Mark L. Lewis
- **Copyright**: Copyright © 2022 Ramadan Elsharif, Mark L. Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12704v1 (`arXiv:2203.12704v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $G$ be a finite group of odd order, $p$ an odd prime, and $k \le \mathbb{C}$ a subfield
containing a primitive $p$-th root of unity. Denote by $\mathrm{Irr}_k(G)$ the set of complex
irreducible characters of $G$ whose values lie in $k$, by $\mathrm{Irr}_{k,p'}(G)$ the subset of
characters in $\mathrm{Irr}_k(G)$ whose degrees are not divisible by $p$, and by
$\mathrm{acd}_k(G)$ and $\mathrm{acd}_{k,p'}(G)$ the respective average character degrees.

The formalization covers all lemmas, theorems, and extremal examples in `arXiv:2203.12704v1`
(Lemmas 2.1–2.4, Lemmas 3.1–3.2, Lemmas 4.1–4.3, Theorem 5.1, Theorem 1.1, and Section 5
Examples 1–3) inside `namespace Papers.arxiv_2203_12704`.

* **Formalization note & repair**: Lemma 3.2 and Theorem 5.1(7) omit the cyclic complement of order
  $121$ acting on $\mathbb{F}_{3^5}$ ($3^5 - 1 = 2 \cdot 121$), for which
  $\mathrm{acd}_k(G) = \mathrm{acd}_{k,3'}(G) = 121 / 41 < 182 / 61$ whenever $k$ contains
  primitive $121$st roots of unity. Both counterexamples and the sharp amended statements are
  formalized; see `## Formalization Notes`.

## Section-to-Module Map

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §1 & §2 Preliminaries ($\mathrm{Irr}_{k,p'}(G)$, $\mathrm{acd}_{k,p'}(G)$, $A^k(G)$, $\mathbb{Q}_n$, normal $p$-complements) | `Papers/arxiv_2203_12704/Defs.lean` | `irrSubfield`, `irrSubfieldPPrime`, `acdSubfield`, `acdSubfieldPPrime`, `charKernelSubfield`, `HasNormalPComplement`, `cyclotomicSubfield`, `index_charKernelSubfield_eq_gcd_of_isCyclic` |
| §2 Lemmas 2.1 & 2.2 (calculus & monotonicity bounds for Frobenius averages) | `Papers/arxiv_2203_12704/BasicInequalities.lean` | `frobeniusDegAvg`, `three_mul_add_two_div_le_frobeniusDegAvg_self`, `three_mul_sub_one_div_le_frobeniusDegAvg_self`, `five_mul_add_four_div_le_frobeniusDegAvg_self`, `three_mul_pow_sub_one_div_mono` |
| §2 Lemmas 2.3 & 2.4 (character extension & quotient monotonicity for $K \cap G' = 1$) | `Papers/arxiv_2203_12704/NormalQuotientReduction.lean` | `exists_linearChar_extension_of_disjoint_commutator`, `mul_linearChar_bij_lyingOver`, `acdSubfieldPPrime_quotient_le_of_le_commutator`, `acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator` |
| §3–§4 Clifford theory on semidirect products $G = V \rtimes H$ | `Papers/arxiv_2203_12704/SemidirectCharacters.lean` | `conjLinearCharMulAction`, `indSemidirectChar`, `charDeg_indSemidirectChar`, `indSemidirectChar_mem_irrSubfieldPPrime_iff`, `irrSet_eq_image_sigma_indSemidirectChar` |
| §3–§4 Cyclic abelian complements (Manz–Wolf Lemma 0.5) & Lemma 4.2 | `Papers/arxiv_2203_12704/SemidirectOrbits.lean` | `isCyclic_of_isMulCommutative_faithful_irred`, `frobenius_acdSubfield_eq`, `semidirect_irrSubfieldPPrime_card_and_sum` |
| §3 Lemmas 3.1 & 3.2 (abelian complement lower bounds & $C_{121}$ counterexample) | `Papers/arxiv_2203_12704/AbelianComplements.lean` | `abelian_complement_acdSubfield_ge`, `abelian_complement_p3_acdSubfield_ge`, `erratum_lem3_2_counterexample_C121` |
| §4 Lemmas 4.1 & 4.3 (nonabelian complement orbit bounds & $\mathrm{acd}_{k,p'}(G)$ bounds) | `Papers/arxiv_2203_12704/NonabelianComplements.lean` | `nonabelian_complement_orbit_bounds`, `nonabelian_complement_acdSubfieldPPrime_ge` |
| §5 Quotient reductions & minimal normal subgroup structure | `Papers/arxiv_2203_12704/QuotientReductionHelpers.lean` | `acdSubfieldPPrime_le_acdSubfield_of_le_three`, `acdSubfield_quotient_le_of_le_commutator`, `acdSubfield_quotient_le_of_isAtom_disjoint_commutator`, `isElemAbelianPGroup_of_minimal_normal_of_solvable` |
| §5 Theorem 5.1 & §1 Theorem 1.1 (main theorems & $C_{121}$ counterexample) | `Papers/arxiv_2203_12704/MainTheorem.lean` | `hasNormalPComplement_of_acdSubfieldPPrime_lt`, `erratum_thm5_1_7_counterexample_Q363`, `hasNormalPComplement_of_acd_lt` |
| §5 Examples 1–3 (sharpness examples for Theorem 5.1) | `Papers/arxiv_2203_12704/Section5Examples.lean` | `example1_frobenius_3p_bounds`, `example2_frobenius_3p2_bounds`, `example3_frobenius_half_p_sub_one_bounds` |
