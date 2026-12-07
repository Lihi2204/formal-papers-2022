# Partial Sums of Generalized Rabotnov Function

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Basem Aref Frasin, *"Partial sums of generalized Rabotnov function"* (`arXiv:2210.14294v3`, October 2022).

## Formalization Notes

### 1. Typographical substitution of $\mathrm{sech}$ for $\mathrm{csch}$ in Corollary 2.4

- **Source location**: `main.tex` (`arXiv:2210.14294v3`), Section 2 (*Special cases*), Corollary 2.4, line 800.
- **Note**: Taking $m = 0$, $\gamma = 1$, $\alpha = 1$, and $\beta = 1$ in Theorem 1.4(ii) (Eq. (7)) gives $\mathbb{R}_{1,1,1}(z) = \sqrt{z}\sinh\sqrt{z}$ and $(\mathbb{R}_{1,1,1})_0(z) = z$, so the quotient $(\mathbb{R}_{1,1,1})_0(z) / \mathbb{R}_{1,1,1}(z)$ is
  $$\frac{z}{\sqrt{z}\sinh\sqrt{z}} = \frac{\sqrt{z}}{\sinh\sqrt{z}} = \sqrt{z}\mathrm{csch}\sqrt{z},$$
  yielding $\mathrm{Re}\{\sqrt{z}\mathrm{csch}\sqrt{z}\} \ge \frac{3}{5}$ on $\mathfrak{U} \setminus \{0\}$. In the second displayed inequality of Corollary 2.4 (line 800), the source text prints $\mathrm{sech}$ (`\sec h`) in place of $\mathrm{csch}$:
  $$\mathfrak{R}\left\{\sqrt{z}\mathrm{sech}\sqrt{z}\right\} \ge \frac{3}{5}, \qquad z \in \mathfrak{U}.$$
  As written with $\mathrm{sech} = 1 / \cosh$, the inequality does not hold on $\mathfrak{U} \setminus \{0\}$ (nor at $z = 0$, where the left-hand side vanishes): for instance, at $z = \frac{1}{16} \in \mathfrak{U} \setminus \{0\}$, one has $\sqrt{z} = \frac{1}{4}$ and
  $$\sqrt{z}\mathrm{sech}\sqrt{z} = \frac{1}{4\cosh(1/4)} \le \frac{1}{4} < \frac{3}{5}.$$
- **Formalized counterexample**: `Papers.arxiv_2210_14294.not_forall_re_cpow_mul_sech_cpow_ge_three_fifths` in [SpecialCases.lean](Papers/arxiv_2210_14294/SpecialCases.lean) proves the negation of the printed inequality on $\mathfrak{U} \setminus \{0\}$ via the explicit witness $z = \frac{1}{16}$.
- **Formalized adjusted formulation**: `Papers.arxiv_2210_14294.re_div_sinh_ge_three_fifths` and `Papers.arxiv_2210_14294.re_cpow_mul_csch_cpow_ge_three_fifths` in [SpecialCases.lean](Papers/arxiv_2210_14294/SpecialCases.lean) prove the intended bound $\mathrm{Re}\{\sqrt{z}\mathrm{csch}\sqrt{z}\} \ge \frac{3}{5}$ for all $z \in \mathfrak{U} \setminus \{0\}$.

## Source & Attribution

- **Title**: *Partial sums of generalized Rabotnov function*
- **Author(s)**: Basem Aref Frasin
- **Copyright**: Copyright © 2022 Basem Aref Frasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14294 (`arXiv:2210.14294v3`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and remarks in Sections 1–2 of `arXiv:2210.14294v3` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_2210_14294`:

- **Section 1 (Definitions, Remark 1.1, Lemmas 1.2–1.3)**:
  - Classical Rabotnov function $R_{\alpha,\beta}(z)$, generalized Rabotnov function $R_{\alpha,\beta,\gamma}(z)$, Mittag-Leffler representations via `Complex.mittagLeffler`, and normalized entire function $\mathbb{R}_{\alpha,\beta,\gamma}(z) = z^{\frac{\gamma}{\gamma+\alpha}} \Gamma(\gamma+\alpha) R_{\alpha,\beta,\gamma}(z^{\frac{1}{\gamma+\alpha}}) \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic`).
  - Five closed-form specializations in Remark 1.1: $\mathbb{R}_{0,-1/3,1}(z) = z e^{-z/3}$, $\mathbb{R}_{1,1/2,1}(z) = \sqrt{2z}\sinh\sqrt{z/2}$, $\mathbb{R}_{1,-1/4,1}(z) = 2\sqrt{z}\sin(\sqrt{z}/2)$, $\mathbb{R}_{1,1,1}(z) = \sqrt{z}\sinh\sqrt{z}$, and $\mathbb{R}_{1,2,1}(z) = \frac{1}{2}\sqrt{2z}\sinh\sqrt{2z}$.
  - Gamma product inequality $(\gamma+\alpha)^{n-1}(n-1)!\,\Gamma(\gamma+\alpha) \le \Gamma((\gamma+\alpha)n)$ (Lemma 1.2) and open-disc modulus bounds on $\mathbb{R}_{\alpha,\beta,\gamma}$, $\mathbb{R}'_{\alpha,\beta,\gamma}$, and the Alexander transform $\mathbb{I}[\mathbb{R}_{\alpha,\beta,\gamma}]$ (Lemma 1.3).
- **Section 1 (Theorems 1.4–1.6)**:
  - Lower bounds on $\mathrm{Re}\bigl(\mathbb{R}_{\alpha,\beta,\gamma}(z) / (\mathbb{R}_{\alpha,\beta,\gamma})_m(z)\bigr)$ and $\mathrm{Re}\bigl((\mathbb{R}_{\alpha,\beta,\gamma})_m(z) / \mathbb{R}_{\alpha,\beta,\gamma}(z)\bigr)$ on $\mathfrak{U} \setminus \{0\}$ (and in removable-singularity `dslope` form on all of $\mathfrak{U}$) for $\alpha \ge 0$, $\gamma \ge 1$, $2(\gamma+\alpha) \ge 3|\beta|$ (Theorem 1.4).
  - Lower bounds on $\mathrm{Re}\bigl(\mathbb{R}'_{\alpha,\beta,\gamma}(z) / (\mathbb{R}_{\alpha,\beta,\gamma})'_m(z)\bigr)$ and $\mathrm{Re}\bigl((\mathbb{R}_{\alpha,\beta,\gamma})'_m(z) / \mathbb{R}'_{\alpha,\beta,\gamma}(z)\bigr)$ on $\mathfrak{U}$ for $\alpha \ge 0$, $\gamma \ge 1$, $\gamma+\alpha \ge 3|\beta|$ (Theorem 1.5).
  - Lower bounds on $\mathrm{Re}\bigl(\mathbb{I}[\mathbb{R}_{\alpha,\beta,\gamma}](z) / (\mathbb{I}[\mathbb{R}_{\alpha,\beta,\gamma}])_m(z)\bigr)$ and $\mathrm{Re}\bigl((\mathbb{I}[\mathbb{R}_{\alpha,\beta,\gamma}])_m(z) / \mathbb{I}[\mathbb{R}_{\alpha,\beta,\gamma}](z)\bigr)$ on $\mathfrak{U} \setminus \{0\}$ (and in `dslope` form on all of $\mathfrak{U}$) for $\alpha \ge 0$, $\gamma \ge 1$, $\gamma+\alpha \ge |\beta|$ (Theorem 1.6).
- **Section 2 (Corollaries 2.1–2.4 and Remark 2.5)**:
  - Specializations of Theorems 1.4 and 1.5 at $m = 0, \gamma = 1$ (Corollaries 2.1–2.4), including a counterexample and adjusted formulation for the $\mathrm{sech}$/$\mathrm{csch}$ typographical substitution in Corollary 2.4 (see `## Formalization Notes`).
  - Univalence $\mathbb{R}_{\alpha,\beta,\gamma} \in \mathcal{R} \subseteq \mathcal{S}$ (`Complex.IsNoshiroWarschawski`, `Complex.IsSchlicht`) on $\mathfrak{U}$ for $\alpha \ge 0$, $\gamma \ge 1$, $\gamma+\alpha \ge 3|\beta|$ (Remark 2.5).

## Module Layout

| Module | Paper Section | Main Results |
|:--- |:--- |:--- |
| [Papers/arxiv_2210_14294.lean](Papers/arxiv_2210_14294/) | All | Top-level re-export of all paper modules |
| [Papers/arxiv_2210_14294/Rabotnov.lean](Papers/arxiv_2210_14294/Rabotnov.lean) | Section 1 (Eqs. (1)–(4), Remark 1.1) | `rabotnov`, `genRabotnov`, `normGenRabotnov`, `isNormalizedAnalytic_normGenRabotnov`, `taylorPartialSum_normGenRabotnov`, and the 5 closed forms of Remark 1.1 |
| [Papers/arxiv_2210_14294/PartialSumBounds.lean](Papers/arxiv_2210_14294/PartialSumBounds.lean) | Sections 1–2 (Lemmas 1.2–1.3, Theorems 1.4–1.6, Remark 2.5) | `mul_factorial_mul_Gamma_le_Gamma_mul`, `norm_normGenRabotnov_le`, `norm_deriv_normGenRabotnov_le`, `norm_alexanderTransform_normGenRabotnov_le`, `re_dslope_normGenRabotnov_div_partialSum_ge`, `re_normGenRabotnov_div_partialSum_ge`, `re_dslope_partialSum_div_normGenRabotnov_ge`, `re_partialSum_div_normGenRabotnov_ge`, `re_deriv_normGenRabotnov_div_partialSum_ge`, `re_deriv_partialSum_div_normGenRabotnov_ge`, `re_dslope_alexanderTransform_normGenRabotnov_div_partialSum_ge`, `re_alexanderTransform_normGenRabotnov_div_partialSum_ge`, `re_dslope_partialSum_div_alexanderTransform_normGenRabotnov_ge`, `re_partialSum_div_alexanderTransform_normGenRabotnov_ge`, `isNoshiroWarschawski_normGenRabotnov`, `isSchlicht_normGenRabotnov` |
| [Papers/arxiv_2210_14294/SpecialCases.lean](Papers/arxiv_2210_14294/SpecialCases.lean) | Section 2 (Corollaries 2.1–2.4) | Corollaries 2.1–2.4 (`re_exp_neg_div_three_ge`, `re_sinh_cpow_ge_five_sevenths`, `re_sin_cpow_ge_thirteen_fifteenths`, `re_sinh_cpow_div_cpow_ge_one_third`, etc.), counterexample `not_forall_re_cpow_mul_sech_cpow_ge_three_fifths`, and adjusted formulation `re_cpow_mul_csch_cpow_ge_three_fifths` |
| `## Formalization Notes` | Section 2 (Corollary 2.4) | Documentation of the $\mathrm{sech}$ vs. $\mathrm{csch}$ typographical discrepancy in Corollary 2.4 |
