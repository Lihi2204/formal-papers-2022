# Formalization of Neretin's Complex Twin of the Selberg Integral (`arXiv:2212.09112v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Yury A. Neretin, *On the Dotsenko-Fateev complex
twin of the Selberg integral and its extensions* (`arXiv:2212.09112v2`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or
unproved conjecture hypotheses.

## Formalization Notes

The notes below record minor sign, index, and typographic discrepancies encountered while formalizing
Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its extensions*
(`arXiv:2212.09112v2`, `main.tex`). None of these items affect the
validity of Neretin's main structural arguments once the corresponding sign or index conventions are
written out explicitly; each item is accompanied by a verified counterexample to the printed
expression under the paper's standing assumptions together with the amended identity proved in
`Papers.arxiv_2212_09112`.

### 1. Sine-Reflection Sign in $\Gamma^{\mathbb{C}}(a \mid a')$ (Eq. (1.6), `main.tex` line 483)

- **Printed formula**: The final equality of Eq. (1.6) writes
  $$\Gamma^{\mathbb{C}}(a \mid a') = i^{a - a'} \frac{\Gamma(a)}{\Gamma(1 - a')} = i^{a' - a} \frac{\Gamma(a')}{\Gamma(1 - a)} = \frac{i^{a' - a}}{\pi} \Gamma(a)\,\Gamma(a') \sin(\pi a').$$
- **Mathematical note**: Applying Euler's reflection formula $\Gamma(a')\Gamma(1 - a') = \pi / \sin(\pi a')$
  to $i^{a - a'} \Gamma(a) / \Gamma(1 - a')$ preserves the prefactor $i^{a - a'}$ rather than
  $i^{a' - a}$. Since $i^{a' - a} = (-1)^{a - a'} i^{a - a'}$ for $a - a' \in \mathbb{Z}$, the
  final expression differs by $-1$ whenever the integer spin $a - a'$ is odd (whereas using
  $\sin(\pi a) = (-1)^{a - a'} \sin(\pi a')$ pairs with $i^{a' - a}$).
- **Counterexample and formalization**:
  - Counterexample at $\mathbf{a} = (5/4 \mid 1/4)$ ($a - a' = 1$):
    `Papers.arxiv_2212_09112.gammaC_paper_sin_reflection_discrepancy_witness` (in `Defs.lean`).
  - Repaired reflection formula: `Complex.gammaC_eq_sin_reflection`.

### 2. Typographic Parameter in Classical Dotsenko–Fateev Identity (Eq. (1.2), `main.tex` line 428)

- **Printed formula**: In the introductory recall of the classical Dotsenko–Fateev formula
  (Eq. (1.2)), the numerator of the $j$-th sine factor writes $\sin\pi(\sigma + (j - 1)\gamma)$
  instead of $\sin\pi(\sigma + (j - 1)\theta)$.
- **Counterexample and formalization**:
  - Counterexample at $n = 2$, $\sigma = \tau = 1/4$, $\theta = 1/8$ (with $\gamma = 0$):
    `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral_gamma_typo_witness` (in
    `DotsenkoFateev.lean`).
  - Amended identity:
    `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq`.

### 3. Prefactor $(-1)^{\boldsymbol{\theta} \cdot n(n - 1)/2}$ in Extended Dotsenko–Fateev–Aomoto Corollary 1.3 (Eq. (1.13), `main.tex` line 632)

- **Printed formula**: Specializing Theorem 1.2 (Eq. (1.9)–(1.10)) to
  $m = n$, Corollary 1.3 (Eq. (1.13)) retains the sign factor $(-1)^{\boldsymbol{\theta} \cdot n(n - 1)/2}$
  from Eq. (1.10):
  $$\int_{\mathbb{C}^n} \prod_{j=1}^n z_j^{\boldsymbol{\sigma} - \mathbf{1}} (1 - z_j)^{\boldsymbol{\tau} - \mathbf{1}} \prod_{1 \le i < j \le n} (z_i - z_j)^{2\boldsymbol{\theta}} \prod_{j=1}^n \mathrm{d}z_j = (-1)^{\boldsymbol{\theta} \cdot n(n - 1)/2} n!\,\pi^n \prod_{j=1}^n \frac{\Gamma^{\mathbb{C}}(\boldsymbol{\sigma} + (j - 1)\boldsymbol{\theta})\,\Gamma^{\mathbb{C}}(\boldsymbol{\tau} + (j - 1)\boldsymbol{\theta})\,\Gamma^{\mathbb{C}}(j\boldsymbol{\theta})}{\Gamma^{\mathbb{C}}(\boldsymbol{\sigma} + \boldsymbol{\tau} + (n + j - 2)\boldsymbol{\theta})\,\Gamma^{\mathbb{C}}(\boldsymbol{\theta})}.$$
- **Mathematical note**: In Section 2.6 (`main.tex` lines 1258–1263), uniting the ordered off-diagonal
  product $\prod_{1 \le \alpha \ne \beta \le n} (z_{n\beta} - z_{n\alpha})^{\boldsymbol{\nu} - \mathbf{1}/\mathbf{2}}$
  with $\prod_{1 \le p < q \le n} (z_{np} - z_{nq})^{\mathbf{1}}$ into
  $\prod_{1 \le i < j \le n} (z_i - z_j)^{2\boldsymbol{\nu}}$ reverses the $n(n - 1)/2$ factors with
  $\alpha < \beta$, contributing the exact same sign $(-1)^{(\nu - \nu') n(n - 1)/2}$ on the
  left-hand side (`Papers.arxiv_2212_09112.neretinTrapezoidIntegrand_self`). The two signs
  therefore cancel, so the integral equals the Gamma product without the $(-1)^{\boldsymbol{\theta} \cdot n(n - 1)/2}$
  prefactor.
- **Counterexample and formalization**:
  - Right-hand side and integral counterexamples at $n = 2$,
    $\boldsymbol{\sigma} = \boldsymbol{\tau} = \boldsymbol{\theta} = (5/8 \mid -3/8)$
    ($\theta - \theta' = 1$, $n(n - 1)/2 = 1$):
    `Papers.arxiv_2212_09112.dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness` (in
    `TrapezoidDefs.lean`) and
    `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_two_nonzeroSpin_witness` (in
    `DotsenkoFateev.lean`).
  - Repaired evaluation: `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq_of_trapezoidConv`,
    `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq_of_two_le`, and
    `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq`.

### 4. Diagonal Index Bound and Orientation Sign in Primary Complex Jacobian (Lemma 2.3, `main.tex` line 913)

- **Printed formula**: Lemma 2.3 states the complex Jacobian of
  $(u_1, \dots, u_n) \mapsto (x_1, \dots, x_{n-1}, y)$ (Eq. (2.5)–(2.6)) as
  $$J(u; z) = \frac{\prod_{1 \le p \le q \le n} (u_p - u_q)}{\prod_{1 \le \alpha < \beta \le n - 1} (z_\beta - z_\alpha)}.$$
- **Mathematical note**: First, the upper-triangular bound $1 \le p \le q \le n$ includes $p = q$,
  which would make the numerator vanish identically; the intended product is $1 \le p < q \le n$.
  Second, evaluating the Cauchy determinant gives an orientation factor $(-1)^{(n-1)(n-2)/2}$
  relative to $\prod_{p < q} (u_p - u_q) / \prod_{\alpha < \beta} (z_\beta - z_\alpha)$. Because
  Lemma 2.2 Step 2 uses only the real Jacobian $|J(u; z)|^2 = J(u; z)^{\mathbf{1}}$, the sign does
  not alter Eq. (2.7).
- **Counterexample and formalization**:
  - Counterexample for $p \le q$:
    `Papers.arxiv_2212_09112.not_det_neretinPrimaryJacobianMatrix_eq_le_formula` (in
    `Jacobians.lean`).
  - Counterexample for omitted $(-1)^{(n-1)(n-2)/2}$ at $n = 3$:
    `Papers.arxiv_2212_09112.not_det_neretinPrimaryJacobianMatrix_eq_unsigned_lt_formula` (in
    `Jacobians.lean`).
  - Repaired determinant and real-Jacobian identity:
    `Papers.arxiv_2212_09112.neretinPrimaryJacobianDet` and
    `Papers.arxiv_2212_09112.fieldPow_neretinPrimaryJacobianDet_unit`.

### 5. Orientation Sign in Dual Complex Jacobian (Lemma 2.5, `main.tex` line 1071)

- **Printed formula**: Lemma 2.5 writes the complex Jacobian of
  $(z_1, \dots, z_n) \mapsto (w_1, \dots, w_n)$ as
  $$J(z; u) = \det_{1 \le p, \alpha \le n}\Bigl\{\frac{\partial w_p}{\partial z_\alpha}\Bigr\} = \frac{\prod_{1 \le \alpha < \beta \le n} (z_\beta - z_\alpha)}{\prod_{1 \le p < q \le n + 1} (u_p - u_q)}.$$
- **Mathematical note**: Factoring $\prod_{1 \le p \ne q \le n + 1} (u_q - u_p)$ in the proof of
  Lemma 2.5 (`main.tex` line 1088) against the Cauchy determinant contributes the
  sign $(-1)^{n(n + 1)/2}$ (for example, at $n = 1$, $w_1 = (z_1 - u_1)/(u_2 - u_1)$ has derivative
  $1/(u_2 - u_1) = -1/(u_1 - u_2)$). As in Lemma 2.3, Lemma 2.4
  uses only the real Jacobian $J(z; u)^{\mathbf{1}} = |J(z; u)|^2$, which is unaffected by the sign.
- **Counterexample and formalization**:
  - Counterexample at $n = 1$:
    `Papers.arxiv_2212_09112.not_det_neretinDualJacobianMatrix_eq_unsigned_formula` (in
    `Jacobians.lean`).
  - Repaired determinant and real-Jacobian identity:
    `Papers.arxiv_2212_09112.neretinDualJacobianDet` and
    `Papers.arxiv_2212_09112.fieldPow_neretinDualJacobianDet_unit`.

## Source & Attribution

- **Title**: *On the Dotsenko-Fateev complex twin of the Selberg integral and its extensions*
- **Author(s)**: Yury A. Neretin
- **Copyright**: Copyright © 2022 Yury A. Neretin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09112 (`arXiv:2212.09112v2`); DOI: https://doi.org/10.1007/s11139-023-00804-3; *Ramanujan Journal*, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, corollary, and proof calculation in Sections 1 and 2 of
`arXiv:2212.09112v2` is formalized inside `namespace Papers.arxiv_2212_09112` on top of canonical
complex-analysis, measure-theory, and special-function foundations:

- **Complex-field power, Gamma, Beta, and Dirichlet integrals (Eq. (1.6), Eq. (1.7),
  Proposition 2.1 / Eq. (2.1)–(2.2))**: Reusable foundations in
  `PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.{Basic,Gamma,Beta,Dirichlet}` define the
  lattice $\Lambda$ (`Complex.FieldExponent`), complex-field power $z^{\mathbf{a}}$
  (`Complex.fieldPow`), Gelfand–Graev–Retakh Gamma function $\Gamma^{\mathbb{C}}(\mathbf{a})$
  (`Complex.gammaC`), Beta integral $\mathrm{B}^{\mathbb{C}}(\mathbf{a}, \mathbf{b})$
  (`Complex.betaC_eq_gammaC_mul_gammaC_div`), and complex Dirichlet integral $D_n^{\mathbb{C}}$
  (`Complex.dirichletC_eq`), and `Papers.arxiv_2212_09112.Defs` exports Proposition 2.1 directly
  inside `namespace Papers.arxiv_2212_09112` (`IsNeretinDirichletConv`, `neretinExtendedBeta_eq`,
  `integrable_neretinDirichlet_iff`, `neretinDirichlet_succ`, `neretinDirichlet_eq`,
  `neretinDirichlet_eq_prod_of_sum_eq_unit`).
- **Anderson–Neretin rational transformations and Jacobians (Lemma 2.3,
  Eq. (2.8), Lemma 2.5)**: Reusable symmetric-power Weyl-chamber change of
  variables in `PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Jacobian` and paper-specific
  pullbacks in `Papers.arxiv_2212_09112.Jacobians` establish the $n!$-sheeted primary and dual
  residue transformations, exact complex Jacobian determinants, and real-Jacobian identities.
- **Main Lemma (Lemma 2.2, Eq. (2.4)) and Dual Lemma (Lemma 2.4,
  Eq. (2.9))**: `Papers.arxiv_2212_09112.MainLemma` and
  `Papers.arxiv_2212_09112.DualLemma` prove both integral evaluations, sharp Lebesgue
  integrability equivalences, and the off-diagonal sign/factorization remark following Lemma 2.2.
- **Theorem 1.1 (Eq. (1.8))**: `Papers.arxiv_2212_09112.TheoremOne` proves
  the closed-form evaluation `neretinTriangleIntegral_eq` over the triangular configuration space
  $\mathcal{C}_n = \mathbb{C}^1 \times \dots \times \mathbb{C}^n$ together with the sharp
  integrability equivalence `integrable_neretinTriangleIntegrand_iff`.
- **Theorem 1.2 (Eq. (1.9)–(1.12)), Auxiliary Integrals
  $H_n^{m, k}$ (Eq. (2.10), Eq. (2.11), Eq. (2.12), Lemma 2.6)**:
  `Papers.arxiv_2212_09112.TrapezoidRecurrence` and `Papers.arxiv_2212_09112.TheoremTwo` prove
  the top-row combination remark, Eq. (2.11), Lemma 2.6, necessity of
  Eq. (1.11) (`isNeretinTrapezoidNecConv_of_integrable`), sufficiency of
  `IsNeretinTrapezoidConv` (`integrable_neretinTrapezoidIntegrand`), and the closed-form evaluation
  `neretinTrapezoidIntegral_eq` over $\mathcal{C}_n^m = \mathbb{C}^m \times \dots \times \mathbb{C}^n$.
- **Extended Dotsenko–Fateev–Aomoto Corollary 1.3 (Eq. (1.13), Remark a)) and Classical Twin of
  the Selberg Integral (Eq. (1.1), Eq. (1.2))**: Using spherical/chordal Hepp-sector
  cluster estimates from
  `PaperLib.Analysis.SpecialFunctions.SelbergIntegral.{SpanningTree,ClusterTree,ChordalMetric,ChordalCluster,Cluster}`,
  `Papers.arxiv_2212_09112.DotsenkoFateevAnalytic` and
  `Papers.arxiv_2212_09112.DotsenkoFateev` derive Corollary 1.3 (Eq. (1.13)) from Theorem 1.2 on
  $\lfloor \boldsymbol{\theta} \rfloor > 0$ and analytically continue it across the full
  Forrester–Warnaar domain (Eq. (1.3)–(1.5)), yielding
  both `dotsenkoFateevIntegral_eq` and the classical sine-reflection factorization
  `dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq` (Eq. (1.2)).

Informal open questions and literature survey remarks in Section 1.4 (such as prospective complex
twins of Heckman–Opdam / Jack functions and Sekiguchi operators) are motivational prose rather than
theorem statements and are outside formal theorem scope. Minor sign, index, and typographic
discrepancies in compiled formulas of `arXiv:2212.09112v2` are documented with verified
counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2212_09112` (`Papers/arxiv_2212_09112.lean`) | Top-level umbrella re-exporting all modules of the formalization |
| `Papers.arxiv_2212_09112.Defs` | $\mathcal{C}_n^m$ and $\mathcal{C}_n$ configuration spaces, measure-preserving row-peeling equivalences, Proposition 2.1 (Eq. (2.1)–(2.2)), and Main/Dual/Theorem-1.1 definitions |
| `Papers.arxiv_2212_09112.TrapezoidDefs` | Definitions for Theorem 1.2, $H_n^{m, k}$, extended Dotsenko–Fateev–Aomoto, and classical $S_n^{\mathbb{C}}$ integrals |
| `Papers.arxiv_2212_09112.Jacobians` | Primary and dual complex Jacobians (Lemma 2.3, Lemma 2.5), residue identity (Eq. (2.8)), and Step 4–5 pullbacks |
| `Papers.arxiv_2212_09112.MainLemma` | Proof of Main Lemma (Lemma 2.2, Eq. (2.4)), sharp convergence equivalence, and off-diagonal remark |
| `Papers.arxiv_2212_09112.DualLemma` | Proof of Dual Lemma (Lemma 2.4, Eq. (2.9)) and sharp convergence equivalence |
| `Papers.arxiv_2212_09112.TheoremOne` | Proof of Theorem 1.1 (Eq. (1.8)) and sharp convergence equivalence on $\mathcal{C}_n$ |
| `Papers.arxiv_2212_09112.TrapezoidRecurrence` | Theorem 1.2 Remark, Eq. (2.11), Lemma 2.6 recurrence, and necessity of Eq. (1.11) |
| `Papers.arxiv_2212_09112.TheoremTwo` | Base-case reduction (Eq. (2.12)), sufficient convergence, and proof of Theorem 1.2 (Eq. (1.9)–(1.10)) |
| `Papers.arxiv_2212_09112.DotsenkoFateevAnalytic` | Forrester–Warnaar integrability, $\boldsymbol{\theta} = 0$ evaluation, holomorphicity, preconnected shift domains, and Selberg sine reflection |
| `Papers.arxiv_2212_09112.DotsenkoFateev` | Extended Dotsenko–Fateev–Aomoto Corollary 1.3 (Eq. (1.13)) and classical identity (Eq. (1.2)) on the full Forrester–Warnaar domain |
