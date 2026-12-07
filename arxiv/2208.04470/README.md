# Equivalence of two canonical lists of elliptic functions (`arXiv:2208.04470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Robert Conte, Liangwen Liao, and Chengfa Wu**,
*"Equivalence of two canonical lists of elliptic functions"*, `arXiv:2208.04470v1` (8 August 2022).
All definitions, lemmas, and theorems are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2208_04470`, using
canonical complex-analysis and elliptic-function carriers (`TauCeti.schwarzian`, `PeriodPair`,
`PeriodPair.weierstrassP`, `PeriodPair.derivWeierstrassP`, `Meromorphic`, `meromorphicOrderAt`,
`Complex.sinh`, `Complex.cosh`, `Complex.exp`).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for details on two minor transcriptional discrepancies in compiled
Equation (8):

1. In (8)$_3$ (`main.tex:307`, $u = \wp^2(z, g_2, 0)$), the compiled display equation omits the
   exponent $2$ on the numerator factor $(80 u^2 - 24 g_2 u + 5 g_2^2)$ (required by the
   Schwarzian calculation and by consistency with $_3$, `main.tex:216-217`, and
   $_3$, `main.tex:345`). Both the amended identity
   (`Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_weierstrassP_sq_sub`) and the counterexample
   refuting the literal unsquared formula
   (`Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_weierstrassP_sq_compiled`,
   `Papers.arxiv_2208_04470.exists_periodPair_weierstrassP_sq_counterexample`) are proved under
   standard Lean axioms.
2. In (8)$_5$ (`main.tex:315`, $u = a / \sinh(a z)$), the compiled display equation omits the factor
   $2$ in the denominator $2(u^2 + a^2)$ (required by the Schwarzian calculation and by
   consistency with $_5$, `main.tex:347`). Both the amended identity
   (`Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_divSinh`) and the counterexample refuting
   the literal formula (`Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_divSinh_compiled`)
   are proved under standard Lean axioms.

### Source Statement Notes and Discrepancies (`arXiv:2208.04470v1`)

This document records two minor transcriptional discrepancies in compiled Equation (8)
(, `main.tex:295-326`) of Robert Conte, Liangwen Liao, and Chengfa Wu,
*"Equivalence of two canonical lists of elliptic functions"*, `arXiv:2208.04470v1` (8 August 2022),
together with their formal repairs and counterexamples in `namespace Papers.arxiv_2208_04470`.

---

### 1. Third equation of  (`main.tex:307`, $u = \wp^2(z, g_2, 0)$)

- **Location in source**: `main.tex:307` (`arXiv:2208.04470v1`, Equation (8)$_3$,
  ).
- **Compiled statement (`main.tex:307`)**:
  $$ \{u; z\}^2 = \frac{9 (80 u^2 - 24 g_2 u + 5 g_2^2)}{64 u (4 u - g_2)^2},
     \qquad u = \wp^2(z, g_2, 0). $$
- **Formalization note**:
  For $u(z) = \wp(z - z_0; g_2, 0)^2$, the Briot–Bouquet binomial equation is
  $(u')^4 = 16 u^3 (4 u - g_2)^2$, and direct computation of the Schwarzian derivative gives
  $$ \{u; z\}^2 = \frac{9 (80 u^2 - 24 g_2 u + 5 g_2^2)^2}{64 u (4 u - g_2)^2}. $$
  In the compiled display line `main.tex:307`, the exponent $2$ on the quadratic factor
  $(80 u^2 - 24 g_2 u + 5 g_2^2)$ in the numerator is omitted. Retaining the square gives
  numerator degree $4$ in $u$, matching the four roots $(u - \sigma_1)^2 (u - \sigma_2)^2$ of the
  first canonical form $_3$ (`main.tex:216-217`) under homographic transformation
  and the leading pole balance $\{u; z\}^2 \sim \frac{225}{4} z^{-4}$ for $u(z) = z^{-4} + \dots$ in
  $_3$ (`main.tex:345`).
- **Lean declarations**:
  - Repaired right-hand side and theorem:
    `Papers.arxiv_2208_04470.secondCanonicalRHS3`,
    `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_weierstrassP_sq_sub`.
  - Literal compiled right-hand side, disproof/counterexample under all standing and local
    hypotheses, and non-vacuity witness:
    `Papers.arxiv_2208_04470.secondCanonicalRHS3Compiled`,
    `Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_weierstrassP_sq_compiled`,
    `Papers.arxiv_2208_04470.exists_periodPair_weierstrassP_sq_counterexample`.

---

### 2. Fifth equation of  (`main.tex:315`, $u = a / \sinh(a z)$)

- **Location in source**: `main.tex:315` (`arXiv:2208.04470v1`, Equation (8)$_5$,
  ).
- **Compiled statement (`main.tex:315`)**:
  $$ \{u; z\} = \frac{a^2 (2 u^2 - a^2)}{u^2 + a^2},
     \qquad u = \frac{a}{\sinh(a z)}. $$
- **Formalization note**:
  For $u(z) = a / \sinh(a z)$ ($a \ne 0$), the first-order binomial equation is
  $(u')^2 = u^4 + a^2 u^2$, and direct computation of the Schwarzian derivative yields
  $$ \{u; z\} = \frac{a^2 (2 u^2 - a^2)}{2 (u^2 + a^2)}. $$
  In the compiled display line `main.tex:315`, the factor $2$ in the denominator is omitted.
  Retaining this factor is also required for the leading pole balance
  $\{v; z\} \sim -\frac{3}{2} z^{-2}$ for $v = \frac{1}{u - i a} = \frac{2 i}{a^3} z^{-2} + \dots$
  in $_5$ (`main.tex:347`) and the balanced form $_5$
  (`main.tex:222-223`).
- **Lean declarations**:
  - Repaired right-hand side and theorem:
    `Papers.arxiv_2208_04470.secondCanonicalRHS5`,
    `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_divSinh`.
  - Literal compiled right-hand side and disproof/counterexample for every $a \ne 0$ (evaluated at
    $z = \frac{\log 2}{a}$, where $\sinh(a z) = 3/4$ and $\cosh(a z) = 5/4$):
    `Papers.arxiv_2208_04470.secondCanonicalRHS5Compiled`,
    `Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_divSinh_compiled`.

## Source & Attribution

- **Title**: *Equivalence of two canonical lists of elliptic functions*
- **Author(s)**: Robert Conte, Liangwen Liao, Chengfa Wu
- **Copyright**: Copyright © 2022 Robert Conte, Liangwen Liao, Chengfa Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04470 (`arXiv:2208.04470v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Module Map

The paper establishes the explicit equivalence (via homographic transformations) between two
canonical lists of differential equations satisfied by elliptic functions and their elementary
degeneracies:

1. **Briot and Bouquet's first-order binomial differential equations** (,
   , `main.tex:170-180`):
   $$ \left(\frac{\mathrm{d}u}{\mathrm{d}z}\right)^k = R(u), $$
   whose four canonical elliptic solutions are homographic transforms of
   $\wp(z - z_0; g_2, g_3)$, $\wp'(z - z_0; 0, g_3)$, $\wp^2(z - z_0; g_2, 0)$, and
   $\wp^3(z - z_0; 0, g_3)$.
2. **Autonomous Schwarzian differential equations** (,
   , , `main.tex:190-326`):
   $$ \{u; z\}^p = R(u), \qquad
      \{u; z\} = \frac{u'''}{u'} - \frac{3}{2}\left(\frac{u''}{u'}\right)^2, $$
   presented both in Ishizaki's balanced pole/zero form and in the second
   canonical form directly satisfied by $\wp$, $\wp'$, $\wp^2$, $\wp^3$,
   $a / \sinh(a z)$, and homographic transforms of $e^{a z}$ (or $\coth(a z / 2)$).
3. **Laurent series and Fuchs indices** (, `main.tex:328-353`):
   For each of the first five equations of , the leading Laurent expansion at a
   pole has Fuchs characteristic polynomial
   $$ (j + 1)\bigl(j^2 - j - (q^2 - 1)\bigr) = 0 \qquad (q \in \{-2, -3, -4, -6\}), $$
   whose roots are $j = -1$ and two irrational numbers $\frac{1 \pm \sqrt{4 q^2 - 3}}{2}$.

### Modules

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2208_04470/Defs.lean` | Homographic transformations (`homography`, `invHomography`), first-order Briot–Bouquet binomial ODE predicates (`SatisfiesBinomialODEAt`, `SatisfiesBinomialODEOnNhd`), autonomous Schwarzian ODE predicate (`SatisfiesSchwarzianODEAt`), form-invariance under homographies (`satisfiesBinomialODEAt_homography`, `satisfiesSchwarzianODEAt_homography`), general reduction from $(u')^k = R(u)$ to $\{u; z\}^p = \widetilde{R}(u)$ (`schwarzian_of_binomial_ode`, `schwarzian_pow_of_binomial_ode_even`, `schwarzian_pow_of_binomial_ode`), and canonical RHS definitions (`ishizakiCanonicalRHS1`..`6`, `briotBouquetBinomialRHS1`..`4`, `secondCanonicalRHS1`..`6`). |
| `Papers/arxiv_2208_04470/BriotBouquetElliptic.lean` | Existence of genuine `PeriodPair` lattices with $g_2 = 0, g_3 = g_3^*$ and $g_2 = g_2^*, g_3 = 0$ (`exists_periodPair_g₂_eq_zero`, `exists_periodPair_g₃_eq_zero`), verification of the four elliptic Briot–Bouquet binomial equations for $\wp, \wp', \wp^2, \wp^3$, and verification of the Theorems 5 and 6 binomial ODEs (`main.tex:275-286`) for $u(z) = -\frac{2 L^3}{27 \wp'(z - z_0)}$ and $u(z) = 1 + \frac{L^4}{32(\wp^2(z - z_0) - L^4/64)}$. |
| `Papers/arxiv_2208_04470/CanonicalSchwarzianLists.lean` | Verification of all six equations of the second canonical list  (`main.tex:295-326`), together with counterexamples and non-vacuity witnesses for the two transcriptional omissions in compiled equations (8)$_3$ and (8)$_5$ (see `## Formalization Notes`). |
| `Papers/arxiv_2208_04470/HomographicEquivalence.lean` | Explicit one-to-one homographic equivalence from the second canonical list  (including the Liao–Wu Theorems 5 and 6 elliptic solutions `thm5Solution` and `thm6Solution`) to the six balanced rational equations of Ishizaki's first canonical list  (`main.tex:205-230, 288-295`), general existence / non-vacuity for Type 1 (`exists_eqList6_of_weierstrassP_homography`), and the converse classification for Type 6 (`exists_homography_exp_of_schwarzian_eq_const`, `main.tex:267-270`). |
| `Papers/arxiv_2208_04470/LaurentFuchsIndices.lean` | Principal Laurent parts, pole orders (`meromorphicOrderAt`), and leading Laurent limits for all five rows of  (`main.tex:342-348`), exact first-order variation of `TauCeti.schwarzian` on perturbed poles (`hasDerivAt_schwarzian_perturbed_pole`), dominant pole asymptotics and Fuchs linearizations of `secondCanonicalRHS1`..`5`, the Fuchs characteristic polynomials $(j+1)(j^2 - j - c) = 0$ for $c \in \{3, 8, 15, 35\}$, and the irrationality of the two non-`-1` Fuchs indices in every case (`main.tex:328-353`). |
| `Papers/arxiv_2208_04470.lean` | Top-level umbrella exporting all five modules. |
