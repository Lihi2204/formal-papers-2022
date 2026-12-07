# Formalization of *The Ariki--Koike algebras and Rogers--Ramanujan type partitions* (`arXiv:2209.07713v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:2209.07713v1`,
Chern–Li–Stanton–Xue–Yee, *The Ariki--Koike algebras and Rogers--Ramanujan type partitions*).

---

### 1. Theorem 1.2 (Eq. (1.3), `main.tex:222–224`)

- **Printed statement**:
  $$
  \sum_{n\ge 0} \sum_{\mu\in \Lambda^{2,2}(n)} y^{\omega(\mu)} x^{n}
  = \frac{1}{2} \prod_{n\ge 1}\frac{(1+x^{2n-1})}{(1- x^{2n})}
  \prod_{n\ge 1} \Big((1+yx^{2n-2})(1+y^{-1}x^{2n}) + (1-yx^{2n-2})(1-y^{-1}x^{2n})\Big)(1- x^{2n}).
  $$
- **Note**: The sum `+` between the two signed factors is placed inside the infinite
  product `\prod_{n \ge 1}` (whose $n$-th factor approaches $2 \ne 1$ as $n \to \infty$, so the
  product diverges for every nonzero $x$ with $|x| < 1$), and `\prod_{n \ge 1} (1 + x^{2n-1})` is
  factored out in front of both summands instead of `\prod_{n \ge 1} (1 - x^{2n-1})` appearing on
  the second summand, as derived in Eq. (4.2) (`main.tex:775`).
- **Counterexample (`Papers.arxiv_2209_07713.thm_one_two_two_literal_false`)**: Proved in
  `Papers/arxiv_2209_07713/BivariateLambda22.lean` at $y = 1, x = 1/2 \in \mathbb{R}$, showing both
  that the second infinite product fails `Multipliable` and that the evaluated RHS disagrees with
  the LHS.
- **Amended formalization**: `bivariateGenFun_two_two_eq_tprod` and `thm_one_two_two_etLambdaSet` in
  `Papers/arxiv_2209_07713/BivariateLambda22.lean`.

---

### 2. Corollary 1.3 (Eq. (1.5) at `main.tex:242` and Eq. (4.25) at `main.tex:1148`)

- **Printed statement**:
  $$
  \sum_{n \ge 0} |\Lambda_\omega^{2,2}(n)| x^n
  = x^{\omega^2 - \omega} \prod_{n \ge 1} \frac{1 + x^{2n-1}}{1 - x^{2n}}
  = \frac{q^{\omega^2 - \omega} (-q; q^2)_\infty}{(q^2; q^2)_\infty}.
  $$
- **Note**: Because the second summand of Eq. (4.2) carries the sign
  $(-1)^\omega$ upon extracting $[x^\omega]$ via Jacobi's triple product identity, the numerator
  equals $\frac{1}{2}\big((-q; q^2)_\infty + (-1)^\omega (q; q^2)_\infty\big)$ rather than
  $(-q; q^2)_\infty$ (effectively dropping a factor of $1/2$ and the alternating term
  $(-1)^\omega (q; q^2)_\infty$). Also, `main.tex:1158` cites Eq. (4.1) in place of Eq. (4.2).
- **Counterexample (`Papers.arxiv_2209_07713.coro_one_three_two_literal_false`)**: Proved in
  `Papers/arxiv_2209_07713/BivariateLambda22.lean` for every $\omega \in \mathbb{Z}$ at
  $x = 1/2 \in \mathbb{R}$, giving a counterexample to both the $q$-Pochhammer and infinite-product displays.
- **Amended formalization**: `residueGenFun_two_two_eq_qPochhammerInf`,
  `residueGenFun_two_two_eq_tprod`, and `coro_one_three_two_etLambdaResidueSet` in
  `Papers/arxiv_2209_07713/BivariateLambda22.lean`.

---

### 3. Coefficient Extraction Eq. (3.7) (`main.tex:758–761`)

- **Printed display**:
  The $q$-exponents in the first and second double sums of `[x^\omega] G_1(x, q)` are printed as
  $2(n^2 + n + k^2) + \omega$ and $2((n+1)^2 + k^2 - k) - \omega$.
- **Note**: Extracting $[x^\omega]$ from Theorem 3.4 (Eq. (3.6),
  `main.tex:742–743`) yields $-\omega$ in the first sum ($q^{2(n^2 + n + k^2) - \omega}$) and
  $+\omega$ in the second sum ($q^{2((n+1)^2 + k^2 - k) + \omega}$), matching Eq. (4.5)
  at `main.tex:914–915`.
- **Counterexample (`Papers.arxiv_2209_07713.g1omega_literal_exponent_false`)**: Proved in
  `Papers/arxiv_2209_07713/RestrictedBipartitions.lean` at $\omega = -1$, $q = 1/4 \in \mathbb{R}$,
  where the literal RHS is bounded above by $16/127 < 1/4 \le \mathrm{LHS}$.
- **Amended formalization**: `residueGenFun_one_two_eq_g1omega` in
  `Papers/arxiv_2209_07713/RestrictedBipartitions.lean`.

---

### 4. Theorem 5.1 (Eq. (5.2), `main.tex:1183`)

- **Printed statement**:
  The numerator factor in Eq. (5.2) is printed as $(-q; q)_{N_{2+\delta_{a+1,2}}}$, and
  Theorem 5.1 states $m \ge 1$ for Eqs. (5.1) and (5.2) jointly.
- **Note**:
  1. Summing over $N_1$ via Eq. (2.4) produces $(-q; q)_{N_2 + \delta_{a+1,2}}$ (matching
     the proof line `main.tex:1204`) rather than $(-q; q)_{N_{2+\delta_{a+1,2}}}$. When $a = 1$,
     $N_{2+\delta_{a+1,2}} = N_3$ depends on $N_3$ instead of $N_2 + 1$.
  2. Eliminating $N_1$ in favor of $N_2$ requires $m \ge 2$ (for $m = 1$ there is no $N_2$ variable).
- **Counterexample (`Papers.arxiv_2209_07713.gen1_literal_subscript_false`)**: Proved in
  `Papers/arxiv_2209_07713/GeneralArikiMathas.lean` for $m = 3$, $a = 1$, $q = 1/10 \in \mathbb{R}$,
  showing the literal $(-q; q)_{N_3}$ series converges to a value strictly less than
  `univariateGenFun 1 3 (1 / 10)`.
- **Amended formalization**: `univariateGenFun_eq_multisum` (for $m \ge 1$) and
  `univariateGenFun_eq_gen1_pochhammer` (for $m \ge 2$) in
  `Papers/arxiv_2209_07713/GeneralLambdaMultisum.lean`.

---

### 5. Theorems 5.6 and 5.7 (Eq. (5.7) at `main.tex:1373` and Eq. (5.9) at `main.tex:1399`)

- **Printed statements**:
  In Eq. (5.7) (summing over $N_1, \dots, N_{2m} \ge 0$) and Eq. (5.9)
  (summing over $N_1, \dots, N_{2m-1} \ge 0$), the quadratic $q$-exponent sum in the numerator is
  printed as $\sum_{i=1}^{m} \binom{N_i + 1}{2} - \sum_{i=1}^{a} N_{2i}$.
- **Note**: Following the derivation at `main.tex:1388–1390`, the upper limit of the
  first sum is $2m$ in Eq. (5.7) ($\sum_{i=1}^{2m} \binom{N_i+1}{2}$) and $2m - 1$ in
  Eq. (5.9) ($\sum_{i=1}^{2m-1} \binom{N_i+1}{2}$), rather than $m$.
- **Counterexamples (`Papers.arxiv_2209_07713.andrews_even_literal_exponent_false`,
  `Papers.arxiv_2209_07713.kim_yee_odd_literal_exponent_false`)**: Proved in
  `Papers/arxiv_2209_07713/AndrewsKimYee.lean` at $(m = 1, a = 0, q = 1/2)$ and
  $(m = 2, a = 0, q = 1/2)$ respectively, showing each truncated-exponent series converges to a
  value strictly greater than the product side.
- **Amended formalization**: `andrews_even_multisum`, `kim_yee_odd_multisum`, and
  `multisum_no_shift_eval` in `Papers/arxiv_2209_07713/AndrewsKimYee.lean`.

## Source & Attribution

- **Title**: *The Ariki--Koike algebras and Rogers--Ramanujan type partitions*
- **Author(s)**: Shane Chern, Zhitai Li, Dennis Stanton, Ting Xue, Ae Ja Yee
- **Copyright**: Copyright © 2022 Shane Chern, Zhitai Li, Dennis Stanton, Ting Xue, Ae Ja Yee (`arXiv:2209.07713v1`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07713v1 (`arXiv:2209.07713v1`, submitted 2022-09-16); later published in *Journal of Algebraic Combinatorics* 60 (2024), no. 2, 491–540 (DOI: https://doi.org/10.1007/s10801-024-01340-z). This formalization targets `arXiv:2209.07713v1`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–5 (and records that Section 6 consists solely of concluding
remarks without formal theorems) of Chern–Li–Stanton–Xue–Yee (`arXiv:2209.07713v1`), built on
canonical `YoungDiagram`, `Nat.Partition`, `MultiPartition`, `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, `QAnalogue.qBinom`, and `QCalculus` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations live inside `namespace Papers.arxiv_2209_07713`. Headline theorems are proved
directly on both the original $(2, \mathbf{t})$-restricted multipartition realization
(`etLambdaSet`, `etLambdaResidueSet`) and the conjugate strict-multipartition realization
(`lambdaSet`, `lambdaResidueSet`). Where compiled formulas in `main.tex`
have typographical discrepancies (Theorem 1.2 Eq. (1.3), Corollary 1.3 Eq. (1.5) / Eq. (4.25),
display Eq. (3.7), Theorem 5.1 Eq. (5.2), and Theorems 5.6–5.7 Eqs. (5.7) / (5.9)), this repository
proves the amended statements and provides compiling real counterexamples documented in
`## Formalization Notes`.

## Module Index & Source Mapping

| Module | Paper Sections & Results |
|:--- |:--- |
| `Papers/arxiv_2209_07713.lean` | Root module re-exporting all 17 leaf modules |
| `Papers/arxiv_2209_07713/Defs.lean` | Sections 2.1, 3 intro, 5 intro: strict & $(e,\mathbf{t})$-restricted multipartitions (`IsERestricted`, `IsETRestricted`, `IsStrictMultiRestricted`), conjugate equivalence `conjMulti`, $p$-modular residue statistics (`twoResidue`), `lambdaSet`, `etLambdaSet`, `lambdaResidueSet`, `etLambdaResidueSet`, and `arikiShift` |
| `Papers/arxiv_2209_07713/HypergeometricLemmas.lean` | Sections 2.2–2.3: integer-indexed $q$-binomial `qBinomInt`, $q$-Pascal identities (Eqs. (2.1)–(2.3)), Heine's second transformation (Eq. (2.8)), and confluent Heine limit Lemma 2.1 (Eq. (2.9)) |
| `Papers/arxiv_2209_07713/WellPoisedPhi21.lean` | Section 2.3: auxiliary well-poised ${}_2\phi_1$ evaluation used in Section 4 |
| `Papers/arxiv_2209_07713/AuxSums.lean` | Section 4.1–4.2 helper identities: finite & infinite $q$-series evaluations for $S_{1,M}$ and $S_{2,M}$ (`auxS2_eq_auxS1`) |
| `Papers/arxiv_2209_07713/BerkovichUncu.lean` | Section 3.1.1: Berkovich–Uncu polynomial `berkovichPoly` and generating series `berkovichGenFun` (`berkovich_poly_eval`, Theorem 3.1), and alternating-sum generating series `altGenFun` over partitions with parts $\le N$ (`altGenFun_eval_sum_qBinom`, `rogers_szego_identity`, `altGenFun_eval_rogers_szego`, Theorem 3.2) |
| `Papers/arxiv_2209_07713/RestrictedBipartitions.lean` | Section 3.1.2–3.1.3: staircase decomposition for strict partitions, Theorems 3.3 & 3.4 (Eqs. (3.3) and (3.6)), `[x^\omega] G_2(x,q)` (Eq. (3.4)), `[x^\omega] G_1(x,q)` (repaired Eq. (3.7)), and literal-exponent counterexample `g1omega_literal_exponent_false` |
| `Papers/arxiv_2209_07713/AuxSeriesH.lean` | Section 4.1: auxiliary double $q$-series $H^+_\omega, H^-_\omega$, convergence, $(r,s)$-reindexing (Eq. (4.5)), and symmetrized splits $G_1(x) \pm G_1(x^{-1})$ |
| `Papers/arxiv_2209_07713/AuxSeriesHRelations.lean` | Section 4.1: functional relations Eq. (4.8) for $H^+_\omega + H^+_{-\omega}$ (`auxHPlus_add_neg`) and Eq. (4.12) for $H^-_{-\omega} = H^-_\omega$ (`auxHMinus_neg`) |
| `Papers/arxiv_2209_07713/BivariateLambda12.lean` | Section 4 & 4.1: Theorem 1.2(1) (Eqs. (1.2), (4.1)), Corollary 1.3(1) (Eqs. (1.4), (4.24)), Corollary 4.1, and total generating function Eq. (4.3) |
| `Papers/arxiv_2209_07713/AuxSeriesI.lean` | Section 4.2: auxiliary double $q$-series $I^-_\omega, I^+_\omega$, convergence, $(r,s)$-reindexing (Eq. (4.14)), splits $G_2(x) \mp x G_2(x^{-1})$ (Eqs. (4.15), (4.20)), and functional relations Eqs. (4.18) and (4.22) |
| `Papers/arxiv_2209_07713/BivariateLambda22.lean` | Section 4, 4.2 & 4.3: amended Theorem 1.2(2) (Eq. (4.2)), amended Corollary 1.3(2), Corollary 4.2, Eq. (4.4), and literal-formula counterexamples `thm_one_two_two_literal_false`, `coro_one_three_two_literal_false` |
| `Papers/arxiv_2209_07713/ParityDissections.lean` | Section 4 (Remarks 4.1–4.2): parity 2-dissections for $|\Lambda^{1,2}(2n)|, |\Lambda^{1,2}(2n+1)|, |\Lambda^{2,2}(2n)|, |\Lambda^{2,2}(2n+1)|$ and Ramanujan's $\varphi(-q)$ / Euler product 2-dissections |
| `Papers/arxiv_2209_07713/StrictPartitionGenFun.lean` | Section 5 intro: `univariateGenFun`, generating functions for strict partitions with exactly $M$ parts (`strictBounded` with parts $\le N$, `sum_strictDiagrams_bounded`, `tsum_card_strictDiagrams_eq`) |
| `Papers/arxiv_2209_07713/GeneralLambdaMultisum.lean` | Section 5: Theorem 5.1 $q$-binomial multisum (Eq. (5.1)), index-reversed multisum, and repaired $q$-Pochhammer multisum (Eq. (5.2), `univariateGenFun_eq_gen1_pochhammer`) |
| `Papers/arxiv_2209_07713/MultisumTransformations.lean` | Sections 5.1.1, 5.1.2, 5.2, 5.3, 5.4: decomposition Lemma 5.8, Corollary 5.9, Lemmas 5.10–5.11, Corollary 5.12, symmetry Theorem 5.4, and transformation Theorem 5.5 |
| `Papers/arxiv_2209_07713/AndrewsKimYee.lean` | Section 5.1.3: Bailey-chain proofs of amended Theorem 5.6 (Andrews even modulus, Eq. (5.7)) and Theorem 5.7 (Kim–Yee odd modulus, Eq. (5.9)), unified `multisum_no_shift_eval`, and counterexamples `andrews_even_literal_exponent_false`, `kim_yee_odd_literal_exponent_false` |
| `Papers/arxiv_2209_07713/GeneralArikiMathas.lean` | Sections 1 & 5: literal-subscript counterexample `gen1_literal_subscript_false`, Theorems 5.2 & 5.3, headline Theorem 1.1 (Ariki--Mathas, Eq. (1.1)), and intended-domain non-vacuity witnesses |
