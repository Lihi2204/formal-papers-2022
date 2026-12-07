# Formalization of `arXiv:2205.09492`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J.-P. Allouche, *"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`, submitted 2022-05-19, `main.tex`).

## Formalization Notes

Compiled-source formula discrepancies observed while formalizing J.-P. Allouche, *"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`, `main.tex`), together with compiling Lean counterexamples and amended statements under standard Lean axioms.

### Compiled-Source Formula Discrepancies

#### 1. Section 5: Difference quotient of $\mathcal{S}_3$ at $1$ (`main.tex:428-431`)

- **Compiled statement (`main.tex:428-431`)**:
  $$\frac{\mathcal{S}_3(x) - \mathcal{S}_3(1)}{x - 1} = - e^{\frac{3}{2}} (1+x)\prod_{n \geq 2} \left(e\left(1 - \frac{1}{n^2}\right)^{n^2}\right).$$
- **Note**: On the right-hand side, $e^{3/2}$ omits $x^2$ in the exponent and $(e(1 - 1/n^2)^{n^2})$ evaluates the inner product at $1$ rather than $x$ (missing $x^2$ in $e^{x^2}(1 - x^2/n^2)^{n^2}$). The literal expression therefore represents the limiting value as $x \to 1$ divided by $2$ (up to $(1+x)$), rather than the difference quotient for general $x \ne 1$. Taking $\lim_{x \to 1}$ yields the intended value $\mathcal{S}_3'(1) = -2\pi$.
- **Lean counterexample**: [`Papers.arxiv_2205_09492.erratum_holcombe_line430_disproof`](Papers/arxiv_2205_09492/KachiAndHolcombe.lean) evaluates both sides at $x = 0$: the left-hand side equals $(\mathcal{S}_3(0) - \mathcal{S}_3(1))/(0 - 1) = -1$, whereas the literal right-hand side equals $-\pi$ by Holcombe's infinite product.
- **Formalization**: [`Papers.arxiv_2205_09492.kurokawaSine_three_diff_quot_eq`](Papers/arxiv_2205_09492/KachiAndHolcombe.lean) proves for all $z \in \mathbb{C}$ with $z \ne 1$:
  $$\frac{\mathcal{S}_3(z) - \mathcal{S}_3(1)}{z - 1} = -e^{\frac{3z^2}{2}} (1 + z) \prod_{n \ge 2} \left(e^{z^2}\left(1 - \frac{z^2}{n^2}\right)^{n^2}\right).$$

#### 2. Section 4, Remark 2: Parenthetical definition of $\mathrm{Li}_k$ (`main.tex:368`)

- **Compiled statement (`main.tex:368`)**:
  `recall that Li$_k(x) := \sum_{n \geq 1} \frac{\sin nx}{n^k}`
- **Note**: In Adamchik's Corollary 1 (and in Section 6, `main.tex:450`), $\mathrm{Li}_k(z) = \sum_{n \ge 1} z^n / n^k$ denotes the polylogarithm. The sine series $\sum_{n \ge 1} \sin(nx)/n^k$ is instead the imaginary part $\mathrm{Im}(\mathrm{Li}_k(e^{ix}))$ (giving the Clausen function $\mathrm{Cl}_k(x)$ for even $k$, whereas odd $k$ use cosine series for $\mathrm{Cl}_k$).
- **Lean counterexample**: [`Papers.arxiv_2205_09492.erratum_remark2_lik_disproof`](Papers/arxiv_2205_09492/Adamchik.lean) provides a counterexample to the literal identification at $k = 2$ and $x = 1$: $\mathrm{Re}(\mathrm{Li}_2(1)) = \sum_{n \ge 1} 1/n^2 > \sum_{n \ge 1} \sin(n)/n^2$.
- **Sharp formulation**: [`Papers.arxiv_2205_09492.adamchikE_eq_polylog_clausen`](Papers/arxiv_2205_09492/Adamchik.lean) uses the standard polylogarithm `MultipleZeta.multiplePolylog` evaluated at $\pm e^{2\pi i x}$, matching Section 6 (`polylog_two_eq_tsum`) and Adamchik's formula.

#### 3. Section 6, Remark 3: Series formula for $\mathrm{Ti}_2$ (`main.tex:508`)

- **Compiled statement (`main.tex:508`)**:
  `Ti$_2(z) := \sum_{j \geq 1} (-1)^{j+1} y^j/j^2$`
- **Note**: In addition to writing $y$ for $z$, the alternating series over all $j \ge 1$ sums to $-\mathrm{Li}_2(-z) = \sum_{j \ge 1} (-1)^{j+1} z^j / j^2$ rather than the inverse tangent integral $\mathrm{Ti}_2(z) = \sum_{k \ge 0} (-1)^k z^{2k+1} / (2k+1)^2$.
- **Lean counterexample**: [`Papers.arxiv_2205_09492.erratum_remark3_ti2_disproof`](Papers/arxiv_2205_09492/Miscellanea.lean) disproves the alternating series at $z = 1$: the literal alternating sum equals $-\mathrm{Li}_2(-1) = \pi^2 / 12 < 8/9 \le G = \mathrm{Ti}_2(1)$.
- **Sharp formulation**: [`Papers.arxiv_2205_09492.inverseTangentIntegral`](Papers/arxiv_2205_09492/Miscellanea.lean) uses the standard odd-index series $\sum_{k \ge 0} (-1)^k z^{2k+1}/(2k+1)^2$, satisfying $\mathrm{Ti}_2(1) = G$ (`inverseTangentIntegral_one`), $\mathrm{Ti}_2(i) = i\pi^2/8$ (`inverseTangentIntegral_I`), and $\mathrm{Ti}_2(z) = (\mathrm{Li}_2(iz) - \mathrm{Li}_2(-iz))/(2i)$ (`inverseTangentIntegral_eq_polylog`).

### Typographical and Notational Notes

- **`main.tex:308` (Section 4)**: The limit defining $E(x)$ writes $\lim_{n \to \infty} \prod_{k=1}^{2N}$ with limit variable $n$ instead of $N$ (later written with $N \to \infty$ in Corollary 2, `main.tex:381,386`). Formalized with $N \to \infty$ in `tendsto_adamchikPartial`.
- **`main.tex:486` (Section 6)**: An extra opening parenthesis appears in `${\mathcal S}_2((1/4)$`.
- **`main.tex:508-509` (Section 6, Remark 3)**: Both $\mathrm{Ti}_2(z)$ and $\chi_2(z)$ write $y$ instead of $z$ in the summand. Formalized with consistent argument $z$ in `inverseTangentIntegral` and `legendreChi`.

## Source & Attribution

- **Title**: *H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik*
- **Author(s)**: J. -P. Allouche
- **Copyright**: Copyright © 2022 J. -P. Allouche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09492 (`arXiv:2205.09492v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, theorems, corollaries, identities in the remarks, and explicit formulas in Sections 1–7 of `arXiv:2205.09492` are formalized. In Section 7 ("Conclusion"), the explicit relation between $\gamma_{\pm x}(-1)$ and Kurokawa's double sine $\mathcal{S}_2$ (Question 1 context) and Euler's identity $\zeta'(-2) = -\zeta(3)/(4\pi^2)$, the constant equivalence, and the M\"uller--Schleicher Gamma-product limit (Question 2 context) are proved; the two open-ended research questions asking whether analogous higher-$\mathcal{S}_r$ relations or an alternative multiple-sine proof exist are prose questions rather than mathematical assertions.
- **Source discrepancies**: Three compiled formula discrepancies in `main.tex` (Section 5 line 430, Remark 2 line 368, and Remark 3 line 508) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Supporting Reusable Modules (`PaperLib`)

- `PaperLib/Analysis/SpecialFunctions/MultipleSine/Kurokawa.lean`: General Kurokawa multiple sine $\mathcal{S}_r$ (`Complex.kurokawaSine`), triple cosine $\mathcal{C}_3$ (`Complex.kurokawaCosThree`), Weierstrass product reductions for $r = 2, 3$, entireness and zeros of odd-order $\mathcal{S}_r$, duplication formula $\mathcal{S}_3(2z) = \mathcal{S}_3(z)^4 \mathcal{C}_3(z)^4$, logarithmic derivatives, Barnes-$G$ representation, and reflection $\mathcal{S}_2(-z) = \mathcal{S}_2(z)^{-1}$.
- `PaperLib/Analysis/SpecialFunctions/MultipleSine/KurokawaValues.lean`: Clausen-function representations of $\mathcal{S}_2$ and $\mathcal{S}_3$ on $(0, 1)$, special values $\mathcal{S}_2(1/4)$, $\mathcal{S}_3(1/2)$, $\mathcal{C}_3(1/4)$, $\mathcal{S}_3'(1) = -2\pi$, and Holcombe's product for $\pi$.

### Paper Modules (`Papers/arxiv_2205_09492/`)

- `Papers/arxiv_2205_09492.lean`: Root module re-exporting all submodules under `namespace Papers.arxiv_2205_09492`.
- `Papers/arxiv_2205_09492/KachiAndHolcombe.lean`: Section 1 $\zeta(3)$ identities (`hu_kim_zeta_three`, `kurokawaSine_three_half_eq_prod`, `kurokawa_zeta_three_eq_log`, `kachiTzermias_zeta_three_product`) and Section 5 (`holcombe_pi_product`, `kurokawaSine_three_deriv_one`, adjusted formulation `kurokawaSine_three_diff_quot_eq`, and disproof `erratum_holcombe_line430_disproof`).
- `Papers/arxiv_2205_09492/BorweinDykshoorn.lean`: Section 3 (`borweinDykshoorn`, meromorphicity and poles at $-2(m+1)$, Melzak's $D(2) = \pi e / 2$, Theorem 1 `borweinDykshoorn_div_neg` and real witness `borweinDykshoorn_div_neg_half_witness`, Corollary 1 `kachiTzermias_catalan_odd` and `kachiTzermias_catalan_even`, Remark 1 `tendsto_borweinDykshoorn_exp_prod`, `borweinDykshoorn_ratio_neg`, `summable_genEulerConstFun`) and Section 7 Question 1 (`hasSum_genEulerConstFunReal_neg_one`, `borweinDykshoorn_eq_exp_genEulerConstFunReal`, `genEulerConstFunReal_neg_sub_eq_log_kurokawaSine_two`).
- `Papers/arxiv_2205_09492/Adamchik.lean`: Section 4 (`adamchikE`, `multipliable_adamchikE`, `tendsto_adamchikPartial`, Theorem 2 `adamchikE_eq_kurokawaSine_three` and `adamchikE_eq_kurokawaCosThree`, Remark 2 `adamchikE_eq_clausen` and `adamchikE_eq_polylog_clausen`, Corollary 2 `adamchik_quarter_product` and `adamchik_half_shifted_product`, and Remark 2 disproof `erratum_remark2_lik_disproof`).
- `Papers/arxiv_2205_09492/Miscellanea.lean`: Section 6 (`clausen_two_eq_log_barnesG_ratio`, `kurokawaSine_two_eq_clausen`, relation $(*)$ `log_barnesG_ratio_eq_sub_log_kurokawaSine_two`, cotangent integrals `kurokawaSine_two_eq_exp_integral_cot` and `integral_mul_cot_eq_add_log_barnesG_ratio`, double-check `relation_star_double_check`, and Remark 3 covering `kinkelinFunction`, `inverseTangentIntegral`, `legendreChi`, and disproof `erratum_remark3_ti2_disproof`).
- `Papers/arxiv_2205_09492/MullerSchleicher.lean`: Section 7 Question 2 (`deriv_riemannZeta_neg_two`, `seven_mul_zeta_three_div_eq`, `mullerSchleicher_rhs_eq`, `mullerSchleicher_limit`, `mullerSchleicher_limit_zetaPrime`, and `mullerSchleicher_limit_zetaDerivNegTwo`).
