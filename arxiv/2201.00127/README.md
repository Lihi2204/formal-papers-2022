# Extremal sequences related to the Jacobi symbol (`arXiv:2201.00127v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Extremal sequences related to the Jacobi symbol* (`arXiv:2201.00127v2`) by
Santanu Mondal, Krishnendu Paul, and Shameek Paul.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2201.00127` were identified, disproved by concrete
Lean counterexamples, and replaced with sharp characterizations below:

1. **Theorems 3.1--3.2 at $\Omega(n) = 2$, $n \equiv 3 \pmod 4$**: Pairs in $U(n) \setminus S(n)$
   such as $[-1, -1]$ in $\mathbb{Z}/91\mathbb{Z}$ are $D$-extremal for $S(n)$ without admitting a
   permutation starting in $S(n)$.
2. **Remarks 3.3 and 4.2 for primes $p \equiv 3 \pmod 4$**: Pairs in $U(p) \setminus Q_p$ such as
   $[3, 3]$ in $\mathbb{Z}/7\mathbb{Z}$ are $D$- and $C$-extremal for $Q_p$ without containing any
   element of $Q_p$.
3. **Lemma 5.6**: The second disjunct omits $p \ge 7$, failing for $n = 35$,
   $p' = 7$, $p = 5$, and $S = [1, 1, 1]$. All downstream applications assume every prime divisor is
   at least $7$.

All references below are to the compiled LaTeX source `main.tex`
(`arXiv:2201.00127v2`, Santanu Mondal, Krishnendu Paul, Shameek Paul, *Extremal sequences related to
the Jacobi symbol*). Each item records a statement discrepancy observed during formalization,
together with a verified Lean 4 counterexample and the repaired formal statement proved under
standard Lean axioms.

### 1. Theorems 3.1 and 3.2 (`main.tex:190`, `main.tex:221`) when $\Omega(n) = 2$ and $n \equiv 3 \pmod 4$

* **Source claim**: Let $n$ be squarefree (and non-prime) with every prime divisor at least $7$ and
  $\Omega(n) = 2$. Theorems 3.1 and 3.2 state that a sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$ is
  $D$-extremal for $S(n)$ if and only if either $S$ is $D$-extremal for $U(n)$ or $S$ is a
  permutation of $(x_1, x_2)$ with $x_1 \in S(n)$ and $-x_2 \in U(n) \setminus S(n)$.
* **Note**: In the proof of Case 2 (`main.tex:208`), eliminating the case $x_1, -x_2 \notin
  S(n)$ yields $(x_1, x_2)$ with $x_1 \in U(n) \setminus S(n)$ and $-x_2 \in S(n)$, rather than
  $x_1 \in S(n)$ and $-x_2 \in U(n) \setminus S(n)$. When $n \equiv 1 \pmod 4$, $-1 \in S(n)$ so
  swapping $(x_1, x_2)$ to $(x_2, x_1)$ restores the literal form; when $n \equiv 3 \pmod 4$,
  $-1 \in U(n) \setminus S(n)$, so pairs $(x_1, x_2)$ with both entries in $U(n) \setminus S(n)$
  satisfy $x_1 \notin S(n)$ and $-x_2 \in S(n)$, and therefore have no permutation beginning with
  an element of $S(n)$.
* **Counterexample**: At $n = 91 = 7 \cdot 13 \equiv 3 \pmod 4$, the sequence $[-1, -1]$ is
  $D$-extremal for $S(91)$ while neither $D$-extremal for $U(91)$ nor a permutation of any
  $[x_1, x_2]$ with $x_1 \in S(91)$ and $-x_2 \in U(91) \setminus S(91)$
  (`Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_ninetyOne_counterexample`).
* **Amended Lean statements**:
  * Exact opposite-coset classification for all $\Omega(n) = 2$:
    `Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two` (requiring
    $(x_1 \in S(n) \land -x_2 \in U(n) \setminus S(n)) \lor (x_1 \in U(n) \setminus S(n) \land
    -x_2 \in S(n))$).
  * Case $n \equiv 1 \pmod 4$ (where the original permutation wording holds):
    `Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_iff_perm_of_cardFactors_eq_two_of_mod_four_eq_one`.
  * Case $n \equiv 3 \pmod 4$ (same-coset pairs in $S(n)$ or $U(n) \setminus S(n)$):
    `Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_iff_of_cardFactors_eq_two_of_mod_four_eq_three`.

### 2. Remarks 3.3 and 4.2 (`main.tex:230-232`, `main.tex:281-283`) for primes $p \equiv 3 \pmod 4$

* **Source claim**: For an odd prime $p$, Remarks 3.3 and 4.2 state that the $D$-extremal and
  $C$-extremal sequences for $S(p) = Q_p$ are precisely permutations of $(x_1, x_2)$ with
  $x_1 \in Q_p$ and $-x_2 \in U(p) \setminus Q_p$.
* **Note**: For the same reason as above, when $p \equiv 3 \pmod 4$ we have
  $-1 \in U(p) \setminus Q_p$, so pairs $(x_1, x_2)$ with both entries in $U(p) \setminus Q_p$
  (equivalently, $x_1 \in U(p) \setminus Q_p$ and $-x_2 \in Q_p$) are both $D$-extremal and
  $C$-extremal for $Q_p$ despite containing no element of $Q_p$.
* **Counterexample**: For $p = 7 \equiv 3 \pmod 4$, the sequence $[3, 3]$ is both $D$-extremal and
  $C$-extremal for $S(7) = Q_7$, yet admits no permutation $[y_1, y_2]$ with $y_1 \in S(7)$
  (`Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_seven_counterexample`).
* **Amended Lean statements**:
  * `Papers.arxiv_2201_00127.isDExtremalSeq_jacobiOneSet_prime_iff_opposite`
  * `Papers.arxiv_2201_00127.isCExtremalSeq_jacobiOneSet_prime_iff_opposite`
  (and in `PaperLib`: `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_opposite`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_opposite`, plus the $p \equiv 1 \pmod 4$ and
  $p \equiv 3 \pmod 4$ refinements).

### 3. Lemma 5.6 (`main.tex:320-322`) missing $p \ge 7$ in its second disjunct

* **Source claim**: Let $n$ be odd and squarefree and let $p' \mid n$ be prime. Suppose $S$ is a
  sequence in $\mathbb{Z}/n\mathbb{Z}$ such that at least two terms of $S$ are coprime to every
  prime divisor of $n$, and suppose either at most one term of $f_{n \mid (n/p')}(S)$ is a unit in
  $\mathbb{Z}/(n/p')\mathbb{Z}$ OR some prime divisor $p$ of $n / p'$ is coprime to at least three
  terms of $S$. Lemma 5.6 concludes that $S$ is an $L(n; p')$-weighted zero-sum sequence.
* **Note**: The second disjunct omits the hypothesis $p \ge 7$ (analogous to Lemma 2.6 at
  `main.tex:168-170`). When $p \in \{3, 5\}$, the reduction $S \bmod p$ can have
  three coprime entries without being a $Q_p$-weighted zero-sum sequence, obstructing lifting to an
  $S(n/p')$-weighted zero-sum sequence modulo $n/p'$ and hence to $L(n; p')$.
* **Counterexample**: For $n = 35 = 5 \cdot 7$, $p' = 7$, $p = 5 \mid 35/7$, and $S = [1, 1, 1]$,
  all literal hypotheses of Lemma 5.6 hold, yet $S$ maps modulo $5$ to $[1, 1, 1]$ (which is not
  $Q_5$-weighted zero-sum) and is not $L(35; 7)$-weighted zero-sum
  (`Papers.arxiv_2201_00127.not_isWeightedZeroSumSeq_jacobiEqPrimeSet_thirtyFive_triple`).
* **Amended Lean statement**:
  `Papers.arxiv_2201_00127.isWeightedZeroSumSeq_jacobiEqPrimeSet_of_le_one_unit_or_three_coprime`,
  which includes `7 ≤ p` in the second disjunct. Every downstream application of Lemma 5.6 in
  Sections 5--7 assumes all prime divisors of $n$ are at least $7$, so all downstream theorems
  (Theorems 5.8, 5.9, 6.2, 6.4, 6.6, 7.2, and 7.3) hold as stated.

## Source & Attribution

- **Title**: *Extremal sequences related to the Jacobi symbol*
- **Author(s)**: Santanu Mondal, Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2022 Santanu Mondal, Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00127 (`arXiv:2201.00127v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, theorems, remarks, and section proofs of `main.tex`
are formalized and proved with zero `sorry`s strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including full formal proofs of the converse directions of
Theorems 6.4, 6.6, and 7.3 (omitted in the preprint for brevity) and verified counterexamples and
adjusted formulations for the three statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Module Map

### Reusable Library Modules (`PaperLib`)

* `PaperLib.Combinatorics.Additive.WeightedZeroSum.Basic`: $A$-weighted zero-sum sequences,
  subsequences, and infixes over additive commutative monoids; weighted Davenport and consecutive
  zero-sum constants $D_A(M)$ and $C_A(M)$; $D$- and $C$-extremal sequences; prefix-sum
  pigeonhole bounds; and coprime-divisor and Chinese Remainder lifting over $\mathbb{Z}/n\mathbb{Z}$.
* `PaperLib.Combinatorics.Additive.WeightedZeroSum.Units`: unit and unit-square weight sets
  $U(n)$ and $U(n)^2$, divisibility-scaling additive embeddings $\mu_d$, and Griffiths'
  unit-weighted zero-sum theorem.
* `PaperLib.Combinatorics.Additive.WeightedZeroSum.QuadResidues`: quadratic-residue weight sets
  $Q_p = U(p)^2$ modulo odd primes, Cauchy--Davenport three-coset covering, evaluations
  $D_{Q_p}(p) = C_{Q_p}(p) = 3$, and $p \bmod 4$ extremal classifications.
* `PaperLib.Combinatorics.Additive.WeightedZeroSum.UnitExtremal`: exact constants
  $D_{U(n)}(n) = \Omega(n) + 1$ and $C_{U(n)}(n) = 2^{\Omega(n)}$ for odd $n$ and the recursive
  characterizations of $D$-extremal and $C$-extremal sequences for $U(n)$.

### Paper Modules (`Papers.arxiv_2201_00127`)

* `Papers.arxiv_2201_00127` (`Papers/arxiv_2201_00127.lean`): root export module.
* `Papers.arxiv_2201_00127.JacobiWeights`: Jacobi symbol on $\mathbb{Z}/n\mathbb{Z}$, prime-power
  projections $x^{(p)}$, definitions and subgroup index properties of $S(n)$ and $L(n; p)$, and
  Chinese Remainder lifting lemmas (Sections 1, 2, 5, and Lemma 6.3).
* `Papers.arxiv_2201_00127.JacobiOne`: zero-sum criteria, constants $D_{S(n)}(n)$ and
  $C_{S(n)}(n)$, characterizations of $D$- and $C$-extremal sequences for $S(n)$, and repaired
  statements with counterexamples for $n = 91$ and $p = 7$ (Sections 1--4).
* `Papers.arxiv_2201_00127.JacobiRelativeConstants`: repaired zero-sum criterion Lemma 5.6
  (requiring $p \ge 7$) and exact evaluations $D_{L(n; p')}(n) = \Omega(n) + 1$ and
  $C_{L(n; p')}(n) = 2^{\Omega(n)}$ for $\Omega(n) \ne 2$ (Section 5).
* `Papers.arxiv_2201_00127.SemiprimeExtremal`: counterexample to the unguarded second disjunct of
  Lemma 5.6 at $(n, p', p) = (35, 7, 5)$, semiprime constants $D_{L(p' q; p')}(p' q) = 4$ and
  $C_{L(p' q; p')}(p' q) = 6$, and full characterizations of $D$- and $C$-extremal sequences for
  $L(p' q; p')$ (Theorems 5.9, 6.6, 7.3, Remark 6.7, Section 8).
* `Papers.arxiv_2201_00127.JacobiRelativeExtremal`: coincidences of $D$-extremal
  ($\Omega(n) \ne 2, 3$) and $C$-extremal ($\Omega(n) \ne 2$) sequences for $L(n; p')$ and
  $U(n)$, together with the $\Omega(n) = 3$ classification (Theorems 6.2, 6.4, 7.2, Remarks 6.1,
  7.1, and $n = 1001$ witness).
