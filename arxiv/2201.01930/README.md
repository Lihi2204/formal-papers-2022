# Codes from Symmetric Polynomials (`arXiv:2201.01930v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint *Codes from symmetric polynomials*
by Mrinmoy Datta and Trygve Johnsen (`arXiv:2201.01930v3`). Every definition, lemma, proposition,
theorem, corollary, remark, table, and worked example in the compiled manuscript (Sections 2–6) is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

The notes below record minor statement discrepancies and boundary conditions identified in
`arXiv:2201.01930v3` (Mrinmoy Datta and Trygve Johnsen, *Codes from symmetric polynomials*) during
Lean 4 formalization, together with their compiling counterexamples and amended theorem statements.

---

### 1. Theorem 2.1 and Corollary 2.2: Boundary Case $|S| = m \ge 2$ and Nonzero Constant Type I Polynomials

- **Source location (`arXiv:2201.01930v3`)**:
  - Section 2, lines 213–218 (Type I definition), Theorem 2.1 (, lines 234–246), and
    Corollary 2.2 (, lines 280–282) of `main.tex`.
- **Note**:
  1. Theorem 2.1 assumes $|S| \ge m$ and states that the upper bound
     $|Z_{S, D}(f)| \le m \mathcal{P}(|S| - 1, m - 1)$ is attained if and only if $f$ is a
     nonconstant Type I polynomial $f = c \prod_{i=1}^m (x_i - b)$ for some $c \in k$ ($c \neq 0$)
     and $b \in S$. When $|S| = m \ge 2$, however, the secondary bound `\eqref{bound2}`,
     $$m \mathcal{P}(|S| - 1, m - 1) - (|S| - m) \mathcal{P}(|S| - 2, m - 2),$$
     coincides with the primary bound $m \mathcal{P}(|S| - 1, m - 1) = m!$ because the subtracted
     term $(|S| - m) \mathcal{P}(|S| - 2, m - 2)$ vanishes. In that boundary case $|S| = m \ge 2$,
     all $m!$ distinguished points in $S^m$ share the same coordinate set $S$, so every elementary
     symmetric polynomial $\sigma_m^i$ is constant on the distinguished points of $S^m$, and any
     nonzero polynomial $f \in \Sigma_m$ vanishing on that single $S_m$-orbit attains
     $|Z_{S, D}(f)| = m! = m \mathcal{P}(|S| - 1, m - 1)$ without needing to be of Type I.
     The exact same boundary phenomenon affects Corollary 2.2 when $m = q \ge 2$
     (take $S = \mathbb{F}_q$): over $\mathbb{F}_2$ ($m = q = 2$), the Type II polynomial
     $1 + x_1 + x_2 \in \Sigma_2$ attains $2 = 2 \mathcal{P}(1, 1)$ distinguished zeros.
  2. Lines 213–218 define Type I polynomials broadly via linear dependence of $f_1$ and $f_2$,
     noting that if $a_m = 0$ then $f$ is a constant polynomial, whereas if $a_m \neq 0$ then
     $f = a_m \prod_{i=1}^m (\alpha + x_i)$. In Theorem 2.1 the authors explicitly write
     "nonconstant Type I polynomial", whereas Corollary 2.2 abbreviates this to
     "$f$ is of Type I" and assumes $m \le q$. A nonzero constant polynomial ($a_m = \dots = a_1 = 0$,
     $a_0 \neq 0$) has $0$ distinguished zeros rather than $m \mathcal{P}(q - 1, m - 1) > 0$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2201_01930.counterexample_basic_eq_when_card_eq_m`
    (`Papers/arxiv_2201_01930/Defs.lean`): over $k = \mathbb{F}_3$ (`ZMod 3`) with $m = 2$ and
    $S = \{0, 1\}$ ($|S| = m = 2$), the linear symmetric polynomial
    $f = 1 - (x_1 + x_2) \in \Sigma_2$ is nonzero and satisfies
    $|Z_{S, D}(f)| = 2 = 2 \mathcal{P}(|S| - 1, 1)$, but is not of the factored Type I form
    $c(x_1 - b)(x_2 - b)$.
  - `Papers.arxiv_2201_01930.counterexample_cor1_nonzero_constant`
    (`Papers/arxiv_2201_01930/Defs.lean`): over $k = \mathbb{F}_3$ (`ZMod 3`) with $m = 1$, the
    constant polynomial $f = 1 \in \Sigma_1$ has linearly dependent split parts $f_1 = 1, f_2 = 0$,
    is nonzero, and has $|Z_{\mathbb{F}_3, D}(f)| = 0 \neq 1 \cdot \mathcal{P}(2, 0) = 1$.
  - `Papers.arxiv_2201_01930.counterexample_cor1_when_card_eq_m`
    (`Papers/arxiv_2201_01930/Defs.lean`): over $k = \mathbb{F}_2$ (`ZMod 2`) with $m = q = 2$,
    the polynomial $f = 1 + x_1 + x_2 = \mathrm{sigmaPoly}\ ![1, 1, 0] \in \Sigma_2$ is nonzero,
    is of Type II (`IsTypeIIPoly ![1, 1, 0]`, hence not Type I even in the broad sense), and
    attains $|Z_{\mathbb{F}_2, D}(f)| = 2 = 2 \mathcal{P}(1, 1)$ while not being factored Type I.
- **Amended statements**:
  - `Papers.arxiv_2201_01930.IsTypeIPoly` formalizes the nonconstant factored Type I condition
    $\exists c \neq 0,\ \exists b,\ f = c \prod_{i=1}^m (x_i - b)$ (with the full linear-dependence
    dichotomy into constant polynomials and factored Type I polynomials proved in
    `Papers.arxiv_2201_01930.eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly`).
  - `Papers.arxiv_2201_01930.card_distinguishedZeros_le` and
    `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_le` prove the upper bound
    $|Z_{S, D}(f)| \le m \mathcal{P}(|S| - 1, m - 1)$ for all $1 \le m \le |S|$.
  - `Papers.arxiv_2201_01930.card_distinguishedZeros_eq_iff` and
    `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_eq_iff` prove the equality
    characterization under $m < |S|$ (or $m = 1 \le |S|$), matching the standing hypothesis
    $m < q$ used throughout Section 3 (Propositions 3.2 and 3.4).

---

### 2. Section 2 (, line 221): Rational Normal Curve Point at Infinity

- **Source location (`arXiv:2201.01930v3`)**:
  - Section 2, line 221 of `main.tex`.
- **Note**:
  - Identifying nonzero elements $f = \sum_{i=0}^m a_i \sigma_m^i \in \Sigma_m \setminus \{0\}$ with
    projective points $[a_0 : a_1 : \dots : a_m] \in \mathbb{P}^m(k)$, line 221 characterizes Type I
    polynomials as points on the rational normal curve written as
    "$[\alpha^m : \cdots : \alpha : 1]$ for some $\alpha \in k$ or $[0 : \cdots : 0 : 1]$".
    For $m \ge 1$, the point $[0 : \cdots : 0 : 1]$ already occurs on the affine chart at $\alpha = 0$
    (representing $c\,\sigma_m^m = c \prod_{i=1}^m x_i$), whereas the homogeneous point at infinity
    $(s = 1, t = 0)$ on $\{[s^m: s^{m-1} t: \dots: t^m] \mid (s, t) \in k^2 \setminus
    \{(0, 0)\}\}$ omitted by the affine parametrization is $[1 : 0 : \cdots : 0]$, representing
    nonzero constant polynomials $a_0 \sigma_m^0$.
- **Verified Lean witnesses and correspondence theorems**:
  - `Papers.arxiv_2201_01930.rncHomogVec_zero_one`,
    `Papers.arxiv_2201_01930.rncHomogVec_one_zero`, and
    `Papers.arxiv_2201_01930.rncHomogVec_one_zero_ne_rncAffineVec`
    (`Papers/arxiv_2201_01930/TypeClassification.lean`) verify that for all $m \ge 1$,
    $[0 : \cdots : 0 : 1]$ equals the $\alpha = 0$ affine-chart point whereas
    $[1 : 0 : \cdots : 0]$ is distinct from every affine-chart point $[\alpha^m : \cdots : \alpha : 1]$.
  - `Papers.arxiv_2201_01930.isTypeIPoly_sigmaPoly_iff_projectivization`,
    `Papers.arxiv_2201_01930.eq_C_sigmaPoly_iff_projectivization`, and
    `Papers.arxiv_2201_01930.not_isTypeIIPoly_iff_projectivization_rnc` formalize the exact
    projective correspondence in $\mathbb{P}^m(k)$ across all affine points and $[1 : 0 : \cdots : 0]$.

---

### 3. Proposition 5.3: Typographical Slip $w = q(q - 1) - 1$ for $w = q(q - 1) - q$

- **Source location (`arXiv:2201.01930v3`)**:
  - Section 5, Proposition 5.3 (, lines 615–628, specifically line 623) of
    `main.tex`.
- **Note**:
  - For $q \ge 4$ even, Proposition 5.3 tabulates the weight distribution $A_w$ of $\mathcal{C}_2$
    from Table 2 (, lines 421–442) via the relation
    $\mathrm{wt}(\mathrm{ev}(f)) = q(q - 1) - |Z_{\mathbb{F}_q, D}(f)|$ (line 585). By Theorem 2.6
    (, line 380) and Table 2 (line 430), the $(q - 1)^2$ inhomogeneous linear
    symmetric polynomials $f = a_0 + a_1(x_1 + x_2)$ with $a_0 a_1 \neq 0$ and $a_2 = 0$ have
    $|Z_{\mathbb{F}_q, D}(f)| = q$ distinguished zeros, and therefore produce $(q - 1)^2$ codewords
    of Hamming weight
    $$w = q(q - 1) - q = q(q - 2).$$
    In Proposition 5.3 (line 623), the condition on the fourth branch is printed as
    "$w = q(q - 1) - 1$" instead of "$w = q(q - 1) - q$". Since $2! \mid |Z_{\mathbb{F}_q, D}(f)|$
    for every $f \in \Sigma_2$ and $q(q - 1)$ is even, every codeword of $\mathcal{C}_2$ has even
    Hamming weight, whereas $q(q - 1) - 1$ is odd for all $q \ge 2$, so $A_{q(q - 1) - 1} = 0$.
- **Compiling counterexample**:
  - `Papers.arxiv_2201_01930.bivariateWeightCount_card_mul_pred_sub_one_eq_zero` and
    `Papers.arxiv_2201_01930.counterexample_evencase_weight_sub_one`
    (`Papers/arxiv_2201_01930/BivariateCodes.lean`): over $F = \mathrm{GaloisField}\ 2\ 2 \cong
    \mathbb{F}_4$ (characteristic $2$, cardinality $q = 4$),
    $A_{4 \cdot 3 - 1} = A_{11} = 0 \neq (4 - 1)^2 = 9$, while $A_{4 \cdot 3 - 4} = A_8 = 9 =
    (4 - 1)^2$.
- **Formalized statement**:
  - `Papers.arxiv_2201_01930.bivariateWeightCount_even`
    (`Papers/arxiv_2201_01930/BivariateCodes.lean`) proves the 5-branch weight distribution formula
    for $\mathcal{C}_2$ over any finite field $F$ of characteristic $2$ with $q = |F| \ge 4$, with
    the fourth branch at $w = q(q - 1) - q$.

## Source & Attribution

- **Title**: *Codes from symmetric polynomials*
- **Authors**: Mrinmoy Datta, Trygve Johnsen
- **Copyright**: Copyright © 2022 Mrinmoy Datta, Trygve Johnsen (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2201.01930](https://arxiv.org/abs/2201.01930) (formalized
  version: `arXiv:2201.01930v3`; published DOI:
  [10.1007/s10623-022-01123-2](https://doi.org/10.1007/s10623-022-01123-2))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided by its authors "as-is" and without
  warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2201_01930/`, the
  umbrella file `Papers/arxiv_2201_01930.lean`, and the accompanying documentation files
  `README.md` constitute an AI-generated formalization adapted from the source
  preprint `arXiv:2201.01930v3` by translating its mathematical definitions, statements, tables,
  and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

Let $k$ be a field (typically a finite field $\mathbb{F}_q$ of cardinality $q$), let $m \ge 1$, and
let $\Sigma_m \subseteq k[x_1, \dots, x_m]$ denote the $(m + 1)$-dimensional $k$-vector space
spanned by the elementary symmetric polynomials $\sigma_m^0 = 1, \sigma_m^1, \dots, \sigma_m^m$.
Evaluating polynomials $f \in \Sigma_m$ at the set $\mathbb{A}_D(\mathbb{F}_q)^m$ of
*distinguished points* (tuples $(a_1, \dots, a_m) \in \mathbb{F}_q^m$ with pairwise distinct
coordinates, of cardinality $\mathcal{P}(q, m) = \binom{q}{m} m!$) yields a linear code
$\mathcal{C}_m$ of length $\mathcal{P}(q, m)$, and evaluating on a set $R_D$ of representatives of
the $S_m$-orbits in $\mathbb{A}_D(\mathbb{F}_q)^m$ yields a reduced linear code $\mathcal{C}'_m$ of
length $\binom{q}{m}$.

All results of `arXiv:2201.01930v3` are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Distinguished zeros and Type I / Type II classification (Section 2)**:
   - Combinatorial properties of $\mathcal{P}(n, r)$, linear independence of
     $\sigma_m^0, \dots, \sigma_m^m$, $\dim_k \Sigma_m = m + 1$, and $m! \mid |Z_{S, D}(f)|$ for
     all $f \in \Sigma_m$.
   - Last-variable decomposition $f = f_1 + x_m f_2$, Type I ($f = c \prod_{i=1}^m (x_i - b)$) and
     Type II ($f_1, f_2$ linearly independent) classification, Theorem 2.1, and
     Corollary 2.2, including amended equality hypotheses ($m < |S|$ when
     $m \ge 2$, $c \neq 0$) and counterexamples documented in `## Formalization Notes`.
   - Absolute irreducibility of Type II symmetric polynomials over every field extension
     (`irreducible_map_sigmaPoly_of_isTypeIIPoly`,
     `irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly`) and the projective correspondence in
     $\mathbb{P}^m(k)$ between Type I polynomials and $k$-rational points of the rational normal
     curve (`not_isTypeIIPoly_iff_projectivization_rnc`), noting $[1 : 0 : \cdots : 0]$ as the
     point at infinity (line 221; see `## Formalization Notes`).
   - Complete 5-branch formulas for $|Z_{\mathbb{F}_q, D}(f)|$ and exact polynomial distributions
     for bivariate symmetric polynomials $f = a_0 + a_1(x_1 + x_2) + a_2 x_1 x_2 \in \Sigma_2$ in
     odd characteristic (Theorem 2.4, Remark 2.5, Table 1, and $q = 3$) and in characteristic $2$
     (Theorem 2.6 and Table 2).
2. **Evaluation codes $\mathcal{C}_m$ and $\mathcal{C}'_m$, Reed–Muller comparison, and
   generalized Hamming weights (Sections 3 and 4)**:
   - Proposition 3.2: for $1 \le m < q$, $\mathcal{C}_m$ is a nondegenerate
     $[\mathcal{P}(q, m), m + 1, (q - m)\mathcal{P}(q - 1, m - 1)]$ linear code generated by its
     $q(q - 1)$ minimum-weight codewords.
   - Remark 3.3 and Section 1 rate comparison: both $\mathcal{C}_m$ and
     $\mathcal{C}'_m$ share relative minimum distance $(q - m)/q$ with the generalized $q$-ary
     Reed–Muller code `TauCeti.reedMullerCode F m s` for every $s \ge 1$, while $\mathcal{C}'_m$
     has strictly higher information rate than $\mathcal{C}_m$ for $2 \le m < q$.
   - Proposition 3.4: for $1 \le m < q$, $\mathcal{C}'_m$ is a nondegenerate
     $\left[\binom{q}{m}, m + 1, \binom{q}{m} - \binom{q - 1}{m - 1}\right]$ linear code.
   - Generalized Hamming weights: scaling identity $d_r(\mathcal{C}_m) = m!\, d_r(\mathcal{C}'_m)$
     (Remark 4.3), upper bounds $d_r(\mathcal{C}_m) \le \mathcal{P}(q, m) - m!\binom{q - r}{m - r}$
     and $d_r(\mathcal{C}'_m) \le \binom{q}{m} - \binom{q - r}{m - r}$ (Proposition 4.2,
     Corollary 4.4), exact top weights $d_{m+1}(\mathcal{C}_m) = m!\binom{q}{m}$ and
     $d_m(\mathcal{C}_m) = m!\left(\binom{q}{m} - 1\right)$ (Proposition 4.5), and the case
     $m = q - 1$ where $\mathcal{C}'_{q-1} = \mathbb{F}_q^q$ and $d_r(\mathcal{C}_{q-1}) = (q - 1)! r$.
3. **Bivariate codes $\mathcal{C}_2$, $\mathcal{C}'_2$, and extension codes $(\mathcal{C}_2)^{(s)}$
   (Section 5)**:
   - Parameters $[q(q - 1), 3, (q - 1)(q - 2)]$ and weight hierarchy
     $(d_1, d_2, d_3) = ((q - 1)(q - 2), q(q - 1) - 2, q(q - 1))$.
   - Weight distributions $A_w$ for odd $q \ge 5$ (Proposition 5.2), $q = 3$, and even $q \ge 4$
     (Proposition 5.3, with the typographical slip $w = q(q - 1) - 1$ vs. $w = q(q - 1) - q$
     repaired and documented via `GaloisField 2 2` in `## Formalization Notes`).
   - Higher weight distribution $A_w^{(r)}$ for $r \in \{0, 1, 2, 3\}$ (Proposition 5.4).
   - Extension code $(\mathcal{C}_m)_E = \mathcal{C}_m \otimes_F E$ constructed canonically via
     `CodingTheory.scalarExtend` (`PaperLib/InformationTheory/Coding/ExtensionWeightEnumerator.lean`),
     shared generator matrix, Jurrius weight enumerator identity proving that
     `Set.weightDistribution (extensionSymmCode F E 2 : Set _) w` equals
     `CodingTheory.jurriusWeightEnumerator (symmCode F 2) w (Fintype.card E)`, and Corollary 5.5
     for odd $q \ge 7$ proved directly on `extensionSymmCode F E 2` and degree-$s$ extensions
     $(\mathcal{C}_2)^{(s)}$.
4. **Trivariate codes $\mathcal{C}_3$ and $\mathcal{C}'_3$ (Section 6)**:
   - General $m = 3$ formulas for $d_1, d_3, d_4$, the count $q(q - 1)$ of minimum-weight codewords,
     and the $q = 4$ formula $d_r(\mathcal{C}_3) = 6r$.
   - General projective-geometry and generator-matrix column characterizations of generalized
     Hamming weights $d_r(C) = n - m_r$ (`Lemma 6.2`, promoted to
     `PaperLib/InformationTheory/GeneralizedHammingWeight/ProjectiveColumns.lean`) via common
     zeros, `Projectivization`, and `TauCeti.multisetOfCols`.
   - Complete analysis of Example 6.1 over $\mathbb{F}_5$: the 10 lexicographically ordered
     $S_3$-orbits, verification of the explicit $4 \times 10$ full-rank generator matrix $M$ with
     nonzero columns and projective Lemma 6.2 instantiation, plane zero counts ($6$ orbit zeros for
     each of the $5$ factored Type I planes, $0$ planes with $5$ orbit zeros, $20$ codewords of
     minimal weight, $40$ codewords of subminimal weight, and $\binom{5}{2} = 10$ four-zero planes),
     the projective line bound ($m_2 = 3$), and the complete weight hierarchies
     $(d_1, d_2, d_3, d_4) = (4, 7, 9, 10)$ for $\mathcal{C}'_3(\mathbb{F}_5)$ and
     $(d_1, d_2, d_3, d_4) = (24, 42, 54, 60)$ for $\mathcal{C}_3(\mathbb{F}_5)$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2201.01930v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (first half: $\Sigma_m$, $Z_{S, D}(f)$, Type I/II, Theorem 2.1, Corollary 2.2) | `Papers/arxiv_2201_01930/Defs.lean` | `arrangements`, `sigmaPoly`, `sigmaSubspace`, `esymmBasis`, `finrank_sigmaSubspace`, `DistinguishedPoint`, `distinguishedZeros`, `fieldDistinguishedZeros`, `factorial_dvd_card_distinguishedZeros`, `factoredTypeIPoly`, `IsTypeIPoly`, `IsTypeIIPoly`, `card_distinguishedZeros_le`, `card_distinguishedZeros_le_of_not_factoredTypeIPoly`, `card_distinguishedZeros_eq_iff`, `card_fieldDistinguishedZeros_le`, `card_fieldDistinguishedZeros_eq_iff`, `counterexample_cor1_when_card_eq_m` |
| Section 2 (lines 213–221: Type II absolute irreducibility and rational normal curve) | `Papers/arxiv_2201_01930/TypeClassification.lean` | `irreducible_sigmaPoly_of_isTypeIIPoly`, `irreducible_map_sigmaPoly_of_isTypeIIPoly`, `irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly`, `rncAffineVec`, `rncHomogVec`, `isTypeIPoly_sigmaPoly_iff_projectivization`, `eq_C_sigmaPoly_iff_projectivization`, `not_isTypeIIPoly_iff_projectivization_rnc` |
| Section 2 (second half: $m = 2$, Theorems 2.4 & 2.6, Remark 2.5, Tables 1 & 2) | `Papers/arxiv_2201_01930/BivariateZeros.lean` | `bivariateSymmPoly`, `bivariateDisc`, `card_fieldDistinguishedZeros_bivariateSymmPoly_odd`, `card_fieldDistinguishedZeros_bivariateSymmPoly_odd_eq_ite`, `bivariateZeroCount`, `bivariateZeroCount_odd`, `bivariateZeroCount_card_three`, `card_fieldDistinguishedZeros_bivariateSymmPoly_even`, `card_fieldDistinguishedZeros_bivariateSymmPoly_even_eq_ite`, `bivariateZeroCount_even` |
| Section 3 ($\mathcal{C}_m$, $\mathcal{C}'_m$, Propositions 3.2 & 3.4, Remark 3.3) & Section 4 ($d_r$, Propositions 4.2 & 4.5, Corollary 4.4) | `Papers/arxiv_2201_01930/SymmetricCodes.lean` | `evalDistinguished`, `symmCode`, `finrank_symmCode`, `hammingMinDist_symmCode`, `relMinDist_symmCode_eq_reedMullerCode`, `card_minWeightCodewords_symmCode`, `span_minWeightCodewords_symmCode`, `OrbitPoint`, `evalReduced`, `reducedSymmCode`, `finrank_reducedSymmCode`, `hammingMinDist_reducedSymmCode`, `relMinDist_reducedSymmCode_eq_reedMullerCode`, `rate_symmCode_lt_rate_reducedSymmCode`, `generalizedHammingWeight_symmCode_eq_factorial_mul`, `generalizedHammingWeight_reducedSymmCode_le`, `generalizedHammingWeight_symmCode_le`, `generalizedHammingWeight_symmCode_succ`, `generalizedHammingWeight_symmCode_self`, `generalizedHammingWeight_symmCode_card_sub_one` |
| Section 5 (lines 568–655: $m = 2$, Definition 5.1, Propositions 5.2–5.4) | `Papers/arxiv_2201_01930/BivariateCodes.lean` | `finrank_symmCode_two`, `hammingMinDist_symmCode_two`, `generalizedHammingWeights_symmCode_two`, `bivariateWeightCount`, `bivariateWeightCount_odd`, `bivariateWeightCount_card_three`, `bivariateWeightCount_even`, `counterexample_evencase_weight_sub_one`, `bivariateSubcodeWeightCount`, `bivariateSubcodeWeightCount_one`, `bivariateSubcodeWeightCount_two`, `bivariateSubcodeWeightCount_three`, `bivariateSubcodeWeightCount_eq` |
| Section 5 (lines 695–708: extension codes $(\mathcal{C}_2)_E$, Jurrius identity, Corollary 5.5) | `Papers/arxiv_2201_01930/BivariateExtension.lean` | `extensionSymmCode`, `extensionSymmCodeEquivTensorProduct`, `symmCodeGenMatrix`, `isGeneratorMatrix_symmCodeGenMatrix`, `isGeneratorMatrix_extensionSymmCode`, `extensionSymmCode_eq_range_evalExtension`, `finrank_extensionSymmCode`, `hammingMinDist_extensionSymmCode`, `extensionWeightEnumerator`, `weightDistribution_extensionSymmCode_two`, `weightDistribution_extensionSymmCode_two_odd`, `weightDistribution_extensionSymmCode_two_odd_card_mul_pred_int`, `exists_extensionSymmCode_two_weightDistribution_odd` |
| Section 6 (lines 713–755, 787–790: general $m = 3$, Lemma 6.2, $\mathbb{F}_5$ setup) | `Papers/arxiv_2201_01930/TrivariateCase.lean` | `generalizedHammingWeight_symmCode_three_one`, `generalizedHammingWeight_symmCode_three_three`, `generalizedHammingWeight_symmCode_three_four`, `generalizedHammingWeight_symmCode_three_of_card_four`, `generalizedHammingWeight_reducedSymmCode_eq_choose_sub_sSup`, `f5OrbitPointTuple`, `f5OrbitPoint`, `f5OrbitEquiv`, `f5GeneratorMatrix`, `f5GeneratorMatrix_eq`, `not_exists_card_orbitZeros_eq_five_f5`, `card_subminWeightCodewords_reducedSymmCode_f5` (reusing `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_*` from `ProjectiveColumns.lean`) |
| Section 6 (lines 721–790: Example 6.1 over $\mathbb{F}_5$, $m_2 = 3$, $d_2 = 42$, $10$ planes) | `Papers/arxiv_2201_01930/TrivariateExample.lean` | `first_three_columns_dependent_f5GeneratorMatrix`, `card_collinear_columns_le_three`, `ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5`, `isGeneratorMatrix_f5GeneratorMatrix`, `linearIndependent_row_f5GeneratorMatrix`, `col_ne_zero_f5GeneratorMatrix`, `generalizedHammingWeight_reduced_f5_projectivization`, `generalizedHammingWeight_reduced_f5_multisetOfCols`, `higherWeightCount_reducedSymmCode_f5_one_six`, `card_fourZeroPlanes_sigmaSubspace_f5`, `card_fourColHyperplanes_f5GeneratorMatrix`, `existsUnique_subminPlane_of_pair_f5`, `generalizedHammingWeight_reducedSymmCode_three_two_f5`, `generalizedHammingWeights_reducedSymmCode_three_f5`, `generalizedHammingWeight_symmCode_three_two_f5`, `generalizedHammingWeights_symmCode_three_f5` |
| Reusable shared coding-theory foundations | `PaperLib/InformationTheory/Coding/ExtensionWeightEnumerator.lean`, `PaperLib/InformationTheory/GeneralizedHammingWeight/ProjectiveColumns.lean` | `CodingTheory.higherWeightCount`, `CodingTheory.jurriusWeightEnumerator`, `CodingTheory.scalarExtendEquivTensorProduct`, `CodingTheory.weightDistribution_scalarExtend_eq_jurriusWeightEnumerator`, `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_commonZeros`, `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_colMem`, `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_projectivization`, `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols` |
| Paper Umbrella | `Papers/arxiv_2201_01930.lean` | Re-exports all eight paper modules above |
