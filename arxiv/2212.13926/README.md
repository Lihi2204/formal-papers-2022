# Formalization of *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Records mathematical statement and formula discrepancies observed while formalizing
Darlison Nyirenda, *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`,
`main.tex`).

## Source & Attribution

- **Title**: *A note on Andrews-MacMahon theorem*
- **Author**: Darlison Nyirenda
- **Source**: https://arxiv.org/abs/2212.13926 (`arXiv:2212.13926v1`, submitted 2022-12-28)
- **Copyright**: Copyright © 2022 Darlison Nyirenda (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (CC BY 4.0, Section 5).
- **Modifications**: AI-generated Lean 4 formalization (`Papers/arxiv_2212_13926.lean`,
  `Papers/arxiv_2212_13926/*.lean`, and `README.md`) adapted from the source
  preprint; no endorsement by the original author is implied.

## Scope

This formalization covers all mathematical definitions, theorems, bijections, proofs, and
remarks in the compiled body of `main.tex` (excluding
`%`-commented draft lines 247–262), with all declarations isolated inside
`namespace Papers.arxiv_2212_13926`. Every theorem is proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- All partition classes (`macMahonMulSet`, `macMahonPartSet`, `andrewsMulSet`,
  `andrewsPartSet`, `nyirendaMulSet`, `nyirendaPartSet`) are defined directly over Mathlib's
  `Nat.Partition n` and `Finset (Nat.Partition n)`.
- For the generalized bijection $\phi : \tilde{A}(n) \to \tilde{B}(n)$ of Sections 2–3,
  the positive-integer hypothesis $a, p \in \mathbb{N}$ of `main.tex` line 90 is modeled as
  $0 < a < p$ with $\gcd(a, p) = 1$ and $r \ge 0$. For the cardinality equality of Theorem 1.3
  (`Papers.arxiv_2212_13926.card_nyirendaMulSet_eq_card_nyirendaPartSet`), the hypothesis
  `0 < a` is dropped altogether (the edge case `a = 0, p = 1` reduces to
  `Finset.univ = Finset.univ`).
- Weight preservation (`WeightPreservation.lean`) follows Section 3 (`lines 135–210`) directly
  through the summation operators `nyirendaSumG`, `nyirendaSumK` and the residue-class
  identities `image_add_mul_Q_eq_range` and `image_add_mul_p_eq_range`.
- One subscript discrepancy in the inverse formula in Section 3 (line 214) is documented
  with a compiling counterexample and repaired in `BijectionProof.lean`; see
  `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (`lines 58–93`) | Partition classes & multiplicity builder | `Papers/arxiv_2212_13926/Defs.lean` | `ofCount`, `macMahonMulSet`, `macMahonPartSet`, `andrewsMulSet`, `andrewsPartSet`, `nyirendaMulSet`, `nyirendaPartSet` |
| Section 2 (`lines 94–133`) | Modular decomposition & forward multiplicities | `Papers/arxiv_2212_13926/GeneralizedBijection.lean` | `nyirendaSplitV`, `nyirendaK`, `nyirendaG`, `nyirendaSplit_unique`, `nyirendaForwardMult`, `mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult` |
| Section 3 (`lines 133, 135–210`) | `G`/`K` summation operators, weight preservation & forward map | `Papers/arxiv_2212_13926/WeightPreservation.lean` | `nyirendaSumG`, `nyirendaSumK`, `image_add_mul_Q_eq_range`, `image_add_mul_p_eq_range`, `nyirendaSumG_split`, `nyirendaSumK_split`, `sum_Icc_nyirendaForwardMult_eq`, `nyirendaForward` |
| Section 3 (`lines 212–243`) | Inverse map, bijectivity & line-214 counterexample | `Papers/arxiv_2212_13926/BijectionProof.lean` | `nyirendaInverseK`, `nyirendaInverseG`, `nyirendaInverseMult`, `nyirendaInverse`, `nyirendaEquiv`, `inverse_line214_counterexample` |
| Sections 1 & 3 (`lines 62–91, 244–246`) | AEPR bijection, Remark 1, Theorems 1.1–1.3, witnesses | `Papers/arxiv_2212_13926/Specializations.lean` | `aeprSplit_unique`, `aeprEquiv`, `andrewsEquiv`, `nyirendaEquiv_one_two_one_eq_aeprEquiv`, `card_macMahonMulSet_eq_card_macMahonPartSet`, `card_andrewsMulSet_eq_card_andrewsPartSet`, `card_nyirendaMulSet_eq_card_nyirendaPartSet` |
| Umbrella | Re-exports all modules | `Papers/arxiv_2212_13926.lean` | — |

## 1. Inverse multiplicity index in Section 3 (line 214)

- **Source location**: Section 3 (*Proof of the bijection*),
  `main.tex`, line 214 (`arXiv:2212.13926`).
- **Note**: For $j = 1, 2, \dots, pr + a - 1$ and $t \ge 0$, line 214 prints
  $$g_{(pr + a)t + j} = p\, d_{(p^2 r + pa)t + j},$$
  omitting the factor of $p$ multiplying $j$ in the subscript of $d$.
  In Section 2 (line 109), the forward mapping defines
  $$d_{(p^2 r + pa)t + pj} = \frac{1}{p} g_{(pr + a)t + j},$$
  while lines 102–107 set $d_f = 0$ on integers not divisible by $p$ or $pr + a$.
  Consequently, the unscaled subscript $(p^2 r + pa)t + j$ evaluates $d$ at residues where
  $d$ vanishes (when $j$ is not a multiple of $p$ or $pr + a$) or collides with other branches,
  so the stated formula does not recover $g_{(pr + a)t + j}$.
- **Counterexample (`Papers.arxiv_2212_13926.inverse_line214_counterexample`)**:
  In `Papers/arxiv_2212_13926/BijectionProof.lean`, take $a = 1$, $p = 2$, $r = 1$, $n = 2$, and
  the partition $\lambda = (1^2) \in \tilde{A}(2)$ (with $h_1 = 2$, $k_1 = 0$, $g_1 = 2$). The
  forward map produces $\mu = \phi(\lambda) = (2^1) \in \tilde{B}(2)$ (with $d_2 = 1$ and
  $d_1 = 0$). Evaluating the printed formula at $t = 0, j = 1$ yields
  $2 \cdot d_{(2^2 \cdot 1 + 2 \cdot 1)\cdot 0 + 1} = 2 d_1 = 0 \neq 2 = g_1$
  (and at $t = 0, j = 2$ gives $2 d_2 = 2 \neq 0 = g_2$, yielding weight $4 \neq 2$).
- **Formalized statement**: Replace the subscript $(p^2 r + pa)t + j$ by $(p^2 r + pa)t + pj$:
  $$g_{(pr + a)t + j} = p\, d_{(p^2 r + pa)t + pj} \qquad (j = 1, 2, \dots, pr + a - 1,\ t \ge 0).$$
  This amended formula is proved to give a two-sided inverse to $\phi$ in
  `Papers.arxiv_2212_13926.nyirendaInverseG`,
  `Papers.arxiv_2212_13926.nyirendaInverseG_mul_add`,
  `Papers.arxiv_2212_13926.nyirendaInverse`, and `Papers.arxiv_2212_13926.nyirendaEquiv`
  (`Papers/arxiv_2212_13926/BijectionProof.lean`).
