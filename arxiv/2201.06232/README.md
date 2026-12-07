# *$k$-Diophantine $m$-tuples in Finite Fields* (`arXiv:2201.06232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Trajan Hammonds, Seoyoung Kim, Steven J. Miller, Arjun Nigam, Kyle Onghai,
Dishant Saikia, and Lalit M. Sharma, *$k$-Diophantine $m$-tuples in Finite Fields*,
`arXiv:2201.06232v1` (2022-01-17), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All references below are to the compiled LaTeX source
`Diophantine_m_tuples_in_finite_fields10.tex.tex`
(`arXiv:2201.06232v1`).

### 1. Omitted pairwise-distinctness condition in Theorem 1.5

- **Location**: Section 1, Theorem 1.5 (lines 189–198).
- **Note**: The displayed set is written as
  $$\#\left\{(a,b,c) \in \mathbb{F}_p^3 : abc + 1 \equiv 0 \pmod p\right\} = \begin{cases} (p-2)(p-3)+4, & p \equiv 1 \pmod 3, \\ (p-2)(p-3), & p \equiv 2 \pmod 3, \end{cases}$$
  omitting the pairwise-distinctness condition $a \neq b$, $b \neq c$, $a \neq c$ (as well as the
  case $p \neq 3$). In the proof (Section 3.2.1, lines 521–558) and in the application to
  $12 N_3(p)$ (line 572), the authors explicitly restrict to triples with $a, b, c$ pairwise
  distinct.
- **Lean counterexample**: Without pairwise distinctness, for every prime $p$ the unrestricted set
  $\{(a, b, c) \in \mathbb{F}_p^3 : a b c + 1 = 0\}$ has cardinality $(p - 1)^2$
  (`Papers.arxiv_2201_06232.card_mul_mul_add_one_eq_zero_triples` in `CountingTriples.lean`).
  At $p = 5$ ($5 \equiv 2 \pmod{3}$) this equals $16 \neq (5 - 2)(5 - 3) = 6$
  (`card_mul_mul_add_one_eq_zero_triples_five_ne`), and at $p = 7$ ($7 \equiv 1 \pmod{3}$) this
  equals $36 \neq (7 - 2)(7 - 3) + 4 = 24$ (`card_mul_mul_add_one_eq_zero_triples_seven_ne`).
- **Formalized statement**: With $a \neq b \land b \neq c \land a \neq c$ (and prime $p \neq 3$),
  the exact formulas $(p - 2)(p - 3) + 4$ ($p \equiv 1 \pmod{3}$) and $(p - 2)(p - 3)$
  ($p \equiv 2 \pmod{3}$) hold and are formalized in
  `card_pairwise_ne_mul_mul_add_one_eq_zero_triples`.

### 2. Typographical digit omission in Table 1 at $p = 229$

- **Location**: Appendix B, Table 1 (line 843).
- **Note**: In the row for $p = 229$ ($229 \equiv 1 \pmod{3}$, $229 = 11^2 + 3 \cdot 6^2$
  with $a = 11$ and $(a + 1)/3 = 4$), the entry for $N_3(229)$ is printed as `97472`, whereas
  Theorem 1.4 gives $\binom{228}{3}/2 + 4 = 974738 + 4 = 974742$ (a missing tens digit `4`).
- **Lean counterexample & repaired value**: `numKDiophantineKTuples_three_229` proves
  $N_3(229) = 974742$ and `numKDiophantineKTuples_three_229_ne` proves $N_3(229) \neq 97472$ in
  `CountingTriples.lean`.

## Source & Attribution

- **Title**: *$k$-Diophantine $m$-tuples in Finite Fields*
- **Author(s)**: Trajan Hammonds, Seoyoung Kim, Steven J. Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma
- **Copyright**: Copyright © 2022 Trajan Hammonds, Seoyoung Kim, Steven J. Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06232 (`arXiv:2201.06232v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, preliminary character-sum and elliptic-curve results,
main existence/counting/asymptotic theorems, all 14 rows of Appendix B Table 1 ($p \le 229$), and
representative endpoint witnesses (`{1, 2, 4, 6}` and `{19, 20, 21, 22}`) from the 330-entry
Appendix B Table 2 ($\mathbb{F}_{23}$) in the compiled source
`Diophantine_m_tuples_in_finite_fields10.tex.tex`
(`arXiv:2201.06232v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The two descriptive `.eps` plots in Appendix B (`graphs.eps`, `loglogplot.eps`)
are outside formalization scope.

- **Canonical carriers**: classical integer and rational Diophantine predicates
  (`Finset.IsDiophantineSet`, `Finset.IsDiophantineTuple`, `Finset.IsRatDiophantineTuple`),
  finite-field quadratic characters (`quadraticChar`), Legendre symbols (`legendreSym`),
  multiplicative characters (`MulChar`), polynomials over `ZMod p`, and Mordell elliptic curves on
  Mathlib's `WeierstrassCurve`.
- **Weil character-sum bound & quadratic pattern estimates**: proved from the function-field
  zeta polynomial Riemann Hypothesis and Kummer covers without external axioms.
- **Gauss's Mordell curve theorem**: proved via Jacobi sums $J(\chi_3, \chi_2)$ in
  $\mathbb{Z}[\omega]$ together with unique Eisenstein decomposition $p = a^2 + 3b^2$
  ($a \equiv 2 \pmod{3}$, $b > 0$) for $p \equiv 1 \pmod{3}$ and direct cubic bijection for
  $p \equiv 2 \pmod{3}$.
- **Existence, exact 3-Diophantine counting, and asymptotics**: full inductive existence proof
  for $1 \le k \le m$, exact formula for $N_3(p)$, and $N_k(p) - p^k / (k! \cdot 2) = O(p^{k - 1}) = o(p^k)$
  along `primeAtTopFilter` for $1 \le k$ (with $k = 0$ oscillation counterexamples).
- **Notes & Formalization notes**: two minor statement/table discrepancies in `arXiv:2201.06232v1` (the
  pairwise-distinctness condition omitted in the display of Theorem 1.5, and a dropped digit in
  Appendix B Table 1 at $p = 229$) are documented with Lean counterexamples and amended statements
  in `## Formalization Notes`.

## Section-to-Module Mapping

| Compiled source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Root re-export | [`Papers/arxiv_2201_06232.lean`](Papers/arxiv_2201_06232/) | Umbrella re-export of all six submodules |
| §1 (Defs 1.1–1.2, Brocard), Appendix B (Tables 1–2) | [`Defs.lean`](Papers/arxiv_2201_06232/Defs.lean) | `IsNatKDiophantineSet`, `IsNatKDiophantineTuple`, `IsKDiophantineSet`, `IsKDiophantineTuple`, `diophantineTupleCount`, `numKDiophantineKTuples`, `modifiedQuadChar`, ordered-to-unordered fiber identity, Brocard & $\mathbb{F}_{23}$ witnesses |
| §2.1, §2.2, §3.2, App. A (§A.1–A.2) | [`GaussEllipticSum.lean`](Papers/arxiv_2201_06232/GaussEllipticSum.lean) | Linear & quadratic Legendre/character sums (`sum_legendreSym_linear`, `sum_legendreSym_quadratic`), unique $p = a^2 + 3b^2$ (`existsUnique_sq_add_three_mul_sq`), `mordellCurve`, Gauss's theorem (`card_mordellCurve_points`), punctured cubic sums |
| §2.3, App. A (Lemmas A.3–A.4) | [`WeilCharacterBound.lean`](Papers/arxiv_2201_06232/WeilCharacterBound.lean) | Weil's bound (`weil_mulChar_sum_bound`, `abs_sum_quadraticChar_eval_le`), `quadPatternCount`, `exists_quadPatternCount_eq_sum_sub`, `abs_quadPatternCount_sub_le`, `card_filter_quadraticChar_add_eq_ge` |
| §1 (Thm 1.3, elliptic remark), §3.1 (Thm 3.1) | [`Existence.lean`](Papers/arxiv_2201_06232/Existence.lean) | `IsKDiophantineTuple.exists_insert_of_bound`, `exists_threeDiophantineTuple`, `exists_kDiophantineKTuple`, `exists_kDiophantineTuple`, `not_exists_zeroDiophantineTuple_of_mod_eight` |
| §1 (Thms 1.4–1.5), §3.2, Appendix B (Table 1) | [`CountingTriples.lean`](Papers/arxiv_2201_06232/CountingTriples.lean) | Hyperbola pairs (`card_ne_mul_add_one_eq_zero_pairs`), cubic triples (`card_pairwise_ne_mul_mul_add_one_eq_zero_triples`), `N_3(p)` closed forms, Table 1 primes ($p = 5 \dots 229$) |
| §1 (Thm 1.6), §3.3 | [`Asymptotics.lean`](Papers/arxiv_2201_06232/Asymptotics.lean) | `primeAtTopFilter`, zero-locus bounds, `sumModifiedQuadChar_isBigO`, `numKDiophantineKTuples_sub_isLittleO`, `numKDiophantineKTuples_isEquivalent`, $k = 0$ sharpness |
