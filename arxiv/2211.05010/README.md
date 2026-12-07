# On a Conjecture of Franušić and Jadrijević: Counter-examples (`arXiv:2211.05010v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On a conjecture of Franušić and Jadrijević: Counter-examples* by Kalyan
Chakraborty, Shubham Gupta, and Azizul Hoque (`arXiv:2211.05010v1` / `arXiv:2211.05010`).

## Formalization Notes

Source: Kalyan Chakraborty, Shubham Gupta, and Azizul Hoque, *On a conjecture of Franušić and
Jadrijević: Counter-examples*, `arXiv:2211.05010v1` (`arXiv:2211.05010`, submitted 2022-11-09).

### 1. Section 2, Lemma 2.2 — Second Equivalence

- **Compiled source statement**: For any square-free $d \in \mathbb{Z}$, all numbers of the form
  $n = (4 m + 2, 4 n + 2) \in \mathbb{Z}[\sqrt{d}]$ can be written as the difference of two squares
  in $\mathbb{Z}[\sqrt{d}]$ if and only if $d \equiv 2 \pmod{4}$ and $x^2 - d y^2 = \pm 2$ is
  solvable in integers (deduced from Dujella and Franušić, *Rocky Mountain J. Math.* **37** (2007),
  429–453, Propositions 5 and 6).
- **Note**: Dujella and Franušić (2007, Proposition 6) formulate their criterion for the
  maximal order $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$, where $d \equiv 1 \pmod{4}$ adjoins
  $(1 + \sqrt{d}) / 2$. In the suborder $\mathbb{Z}[\sqrt{d}]$ itself, when $d \equiv 5 \pmod{8}$
  is square-free and $x^2 - d y^2 = \pm 4$ admits a solution in odd integers $x, y$, every element
  of the form $(4 m + 2) + (4 n + 2)\sqrt{d} \in \mathbb{Z}[\sqrt{d}]$ is also a difference of two
  squares in $\mathbb{Z}[\sqrt{d}]$, even though $d \not\equiv 2 \pmod{4}$.
- **Counterexample in Lean**: `Papers.arxiv_2211_05010.counterexample_four_add_two_isDiffOfSquares_five`
  (`Papers/arxiv_2211_05010/SquareDifferences.lean`) proves on `ℤ√5` that $d = 5$ is square-free,
  every $(4 m + 2, 4 n + 2) \in \mathbb{Z}[\sqrt{5}]$ is a difference of two squares in
  $\mathbb{Z}[\sqrt{5}]$ (using $3^2 - 5 \cdot 1^2 = 4$), and $5 \not\equiv 2 \pmod{4}$.
- **Adjusted formulation and downstream impact**:
  `Papers.arxiv_2211_05010.forall_four_add_two_four_add_two_isDiffOfSquares_iff` proves that for
  any square-free $d \in \mathbb{Z}$, every $(4 m + 2, 4 n + 2) \in \mathbb{Z}[\sqrt{d}]$ is a
  difference of two squares if and only if either ($d \equiv 2 \pmod{4}$ and $x^2 - d y^2 = \pm 2$
  is solvable in $\mathbb{Z}$) or ($x^2 - d y^2 = \pm 4$ is solvable in odd integers $x, y$). Under
  the standing hypothesis $d \equiv 2 \pmod{4}$ used throughout Section 5,
  `Papers.arxiv_2211_05010.forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two`
  confirms that the equivalence with integer solvability of $x^2 - d y^2 = \pm 2$ holds as stated,
  so all downstream results in Section 5 remain unaffected.

### 2. Section 2, Lemma 2.3 — Exclusion of $d = 1$

- **Compiled source statement**: For a square-free $d \in \mathbb{Z}$, if $\{a_1, a_2, a_3, a_4\}$
  is a quadruple in $\mathbb{Z}[\sqrt{d}]$ with the property $D(n)$, then for any nonzero
  $w \in \mathbb{Z}[\sqrt{d}]$, $\{w a_1, w a_2, w a_3, w a_4\}$ is a quadruple in
  $\mathbb{Z}[\sqrt{d}]$ with the property $D(w^2 n)$.
- **Note**: Because $1 \in \mathbb{Z}$ is square-free (having only unit divisors), the formal
  statement admits $d = 1$, where $\mathbb{Z}[\sqrt{1}]$ contains nonzero zero divisors
  $(1 + \sqrt{1})(1 - \sqrt{1}) = 0$. Scaling a $D(4)$-quadruple contained in the ideal
  $(1 - \sqrt{1})$ by $w = 1 + \sqrt{1} \ne 0$ annihilates every element to $0$, violating the
  nonzero condition of a $D(w^2 n)$-quadruple. (Clearly the intended domain $\mathbb{Z}[\sqrt{d}]
  \subset \mathbb{C}$ with $d \neq 1$ avoids square discriminants.)
- **Counterexample in Lean**: `Papers.arxiv_2211_05010.counterexample_quadruple_mul_left_zsqrtd_one`
  (`Papers/arxiv_2211_05010/PreliminaryDescent.lean`) exhibits the explicit $D(4)$-quadruple
  $\{k (1 - \sqrt{1}) \mid k \in \{1, 3, 8, 120\}\}$ in $\mathbb{Z}[\sqrt{1}]$ and multiplier
  $w = 1 + \sqrt{1} \ne 0$, verifying `Squarefree (1 : ℤ)` and proving that the scaled set fails
  `IsRingDiophantineTuple (w ^ 2 * 4) 4`.
- **Formalization**: `Papers.arxiv_2211_05010.quadruple_mul_left_of_not_isSquare` proves the
  scaling lemma under $\neg \mathrm{IsSquare}\ d$, and
  `Papers.arxiv_2211_05010.quadruple_mul_left_zsqrtd` adds the single exclusion $d \neq 1$.

### 3. Section 4, Case 1 — Citation of Lemma 3.1(ii)

- **Compiled source statement**: In Section 4, Case 1 ($n = (4 m + 1, 4 k)$), the factorization
  $3 n = (-6 \alpha - 3, 6 \beta + 3)(2 \alpha + 1, 2 \beta + 1)(4 m + 1, 4 k)$ is justified by
  citing part (i) of Lemma 3.1.
- **Note**: Part (i) of Lemma 3.1 characterizes elements of norm $1$, which have the form
  $(6 a_1 \pm 1, 6 b_1)$ (with even imaginary part), whereas the identity
  $(-6 \alpha - 3, 6 \beta + 3)(2 \alpha + 1, 2 \beta + 1) = 3$ relies on an element
  $(2 \alpha + 1, 2 \beta + 1)$ of norm $-1$ with both coordinates odd, which is supplied by
  part (ii) of Lemma 3.1 ($(6 a \pm 3, 6 b \pm 1)$).
- **Formalization**: `Papers.arxiv_2211_05010.infinite_quadruples_four_add_one_four`
  (`Papers/arxiv_2211_05010/InfiniteQuadruples.lean`) proves Case 1 using a norm-$-1$ unit from
  Lemma 3.1(ii), with no impact on the statement or proof of Theorem 1.1.

## Source & Attribution

- **Title**: *On a conjecture of Franušić and Jadrijević: Counter-examples*
- **Author(s)**: Kalyan Chakraborty, Shubham Gupta, Azizul Hoque
- **Copyright**: Copyright © 2022 Kalyan Chakraborty, Shubham Gupta, Azizul Hoque (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05010 (`arXiv:2211.05010v1` / `arXiv:2211.05010`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2211_05010` and depend only on **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero megatheorems**.

- **Unconditional results (Sections 1–5)**:
  - Partition $\mathbb{Z}[\sqrt{d}] = \mathcal{S} \sqcup \mathcal{T}$ modulo $(4, 4)$, nonexistence
    of $D(n)$-quadruples for $n \in \mathcal{S}$ when $d \equiv 2 \pmod{4}$, scaling of
    $D(n)$-quadruples (with the $d = 1$ zero-divisor exclusion documented in `## Formalization Notes`),
    conic–hyperbola solution finiteness, and Euler-type quadruple completion
    (`PreliminaryDescent.lean`).
  - Narrow ray-class / Chebotarev density proof that for squarefree $d \equiv 2 \pmod{4}$,
    infinitely many primes $p \equiv 3 \pmod{4}$ are represented as
    $(2 m + 1)^2 - d (2 k + 1)^2 = p$ (`PrimeRepresentation.lean`).
  - Characterizations of differences of two squares of the forms $(4 m + 2, 4 n)$ and
    $(4 m + 2, 4 n + 2)$ in $\mathbb{Z}[\sqrt{d}]$, including the sharp condition covering
    $d \equiv 5 \pmod{8}$ and the $d = 5$ counterexample documented in `## Formalization Notes`
    (`SquareDifferences.lean`).
  - Deduction of $d \equiv 10 \pmod{48}$, residue-class characterizations and infinitude of
    elements of norms $1, -1, 6, -6$, nonexistence of elements of norm $\pm 2$, and verification of
    Table 1 discriminants $d \in \{10, 58, 106, 202, 298\}$ (`PellNorms.lean`).
  - Infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ across all five congruence classes
    $(4 m + 1, 4 k)$, $(4 m + 1, 4 k + 2)$, $(4 m + 3, 4 k)$, $(4 m + 3, 4 k + 2)$, and
    $(4 m + 2, 4 k + 2)$ (`InfiniteQuadruples.lean`).
  - Solvability of $x^2 - 2 p y^2 = -1$ for primes $p \equiv 5 \pmod{8}$, Bunyakovsky admissibility
    (`Polynomial.IsBunyakovsky`) of $p_{\pm}(X) = 72 X^2 \pm 48 X + 5$, and the explicit
    $D(26 + 6\sqrt{10})$- and $D(18 + 2\sqrt{58})$-quadruples in $\mathbb{Z}[\sqrt{10}]$ and
    $\mathbb{Z}[\sqrt{58}]$ (`BunyakovskyFamilies.lean`).
  - Refutation of `Ring.HasFranusicJadrijevicProperty (ℤ√d)` (and on all five Table 1 rings) and
    refutation of `FranusicJadrijevicConjecture` (`Counterexamples.lean`).
- **Conditional result under Bunyakovsky's conjecture (Section 5, Conjecture 5.1)**:
  - `infinite_counterexample_discriminants_of_bunyakovsky` proves that assuming
    `Polynomial.BunyakovskyConjecture` (imported from `PaperLib.NumberTheory.Bunyakovsky.Basic`),
    infinitely many positive squarefree integers $d \equiv 2 \pmod{4}$ yield rings
    $\mathbb{Z}[\sqrt{d}]$ failing `Ring.HasFranusicJadrijevicProperty`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2211_05010.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2211_05010/PreliminaryDescent.lean` | Section 1 conjecture and Section 2 descent, scaling, finiteness, and Euler completion |
| `Papers/arxiv_2211_05010/PrimeRepresentation.lean` | Ray-class / Chebotarev prime representations in quadratic fields |
| `Papers/arxiv_2211_05010/SquareDifferences.lean` | Difference-of-two-squares criteria in $\mathbb{Z}[\sqrt{d}]$ and $d = 5$ counterexample |
| `Papers/arxiv_2211_05010/PellNorms.lean` | Section 3 norm congruences/infinitude, norm-$\pm 2$ nonexistence, and Table 1 witnesses |
| `Papers/arxiv_2211_05010/InfiniteQuadruples.lean` | Section 4 Cases 1–5 and main infinitude theorem (`infinite_quadruples_of_mem_five_classes`) |
| `Papers/arxiv_2211_05010/BunyakovskyFamilies.lean` | Negative Pell solvability at $2 p$ ($p \equiv 5 \pmod 8$), $p_{\pm}(X)$ Bunyakovsky admissibility, and Section 5.1 examples |
| `Papers/arxiv_2211_05010/Counterexamples.lean` | Unconditional refutations of Conjecture 1.1 and Bunyakovsky-conditional infinitude of counterexample rings |
