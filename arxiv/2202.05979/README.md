# On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems

Lean 4 formalization of the mathematical definitions, probability distributions, special-function
identities, propositions, analytical secrecy properties, and formal statement-discrepancy proofs in
`arXiv:2202.05979v1`.

> **Important Note on Refuted Formula Eq. (12):** The infinite-series formula for the coherent
> secrecy outage probability $\mathcal{P}_{out}^C$ in Section III.A, Proposition 3, Eq. (12)
> (`PLS_RIS_uncertainty.tex:185`, `arXiv:2202.05979v1`) does not hold as stated against the paper's
> defining SOP integral $\int_0^\infty F_B^C(R_s \gamma + W) f_E^C(\gamma)\,d\gamma$
> (`PLS_RIS_uncertainty.tex:317`): for every summation index $k > L$, the classical Mellin–Barnes
> upper and lower pole sets of $G_{3,3}^{2,3}$ collide ($a_3 - b_2 = k - L \in \mathbb{Z}_{\ge 1}$)
> and the corresponding Appendix B termwise integral diverges (is non-integrable on $(0, \infty)$).
> Under the canonical `Real.meijerG` convention, the $k > L$ summands vanish identically, reducing
> the series to a polynomial of degree $L$ in $W = 2^{R_t} - 1$ that diverges as $R_t \to \infty$.
> See **Refuted Key Results**, **Statement Discrepancies and Mathematical Notes** below, and
> `## Formalization Notes`.

## Formalization Notes

1. **Refuted coherent SOP series in Proposition 3, Eq. (12) (`PLS_RIS_uncertainty.tex:185`,
   `arXiv:2202.05979v1`):**
   In Appendix B, Eq. (21) (`PLS_RIS_uncertainty.tex:317`), the authors define
   $\mathcal{P}_{out}^C = \int_0^\infty F_B^C(R_s \gamma + W) f_E^C(\gamma)\,d\gamma$, substitute
   $y = \frac{R_s \gamma + W}{4\bar{\gamma}_B}$, and apply Prudnikov–Brychkov–Marichev Vol. 3
   Eq. (2.24.1.3) by expanding $G_{0,2}^{2,0}(y \mid -; L, 0)$ in powers of $W$. The $k$-th
   Mellin-convolution integral pairs $G_{0,2}^{2,0}(R_s \gamma / (4\bar{\gamma}_B) \mid -; L - k, 0)$
   with $G_{1,3}^{2,1}(R_i^\delta \gamma / (4\bar{\gamma}_E) \mid -2/\delta; L - 1, 0, -1 - 2/\delta)$.
   This integral converges and evaluates via Gradshteyn–Ryzhik Eq. (7.811.1) only for $0 \le k \le L$
   (`Papers.arxiv_2202_05979.sopCoherent_term_eq_integral`). For every $k \ge L + 1$, the
   integrand diverges at $\gamma = 0^+$ and fails to be integrable on $(0, \infty)$
   (`Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt`), and the classical
   Mellin–Barnes pole sets of $G_{3,3}^{2,3}$ collide at $u = 0$ because
   $a_3 - b_2 = (k - L) - 0 \in \mathbb{Z}_{\ge 1}$
   (`Papers.arxiv_2202_05979.not_meijerGSeparated_sopCoherentTerm_of_lt`). Under canonical
   `Real.meijerG`, the $k > L$ summands vanish (`Papers.arxiv_2202_05979.sopCoherentTerm_eq_zero_of_lt`),
   so the series collapses to a finite polynomial of degree $L$ in $W = 2^{R_t} - 1$
   (`Papers.arxiv_2202_05979.sopCoherentSeries_eq_sum_range`) whose magnitude grows without bound
   as $R_t \to \infty$, disagreeing with the $[0, 1]$-valued integral `sopIntegral` for every
   positive channel (`Papers.arxiv_2202_05979.exists_sopCoherentSeries_ne_sopIntegral`,
   instantiated in `Papers.arxiv_2202_05979.sectionIV_exists_sopCoherentSeries_ne_sopIntegral`
   with non-vacuity witness `Papers.arxiv_2202_05979.sectionIVChannel_positive_witness`). At
   $W = 0$, the $k = 0$ term coincides with `sopLowerCoherent`
   (`Papers.arxiv_2202_05979.sopCoherentSeries_zero_eq_sopLowerCoherent`).
2. **Chain-rule scaling factor $\frac{1}{4\bar{\gamma}_B}$ in Section II.B, Eq. (3)
   (`PLS_RIS_uncertainty.tex:96-102`, `arXiv:2202.05979v1`):**
   On the second line of Eq. (3), converting the Bessel-$K$ density $f_B^C(\gamma)$ to
   $G_{0,2}^{2,0}$ via Gradshteyn–Ryzhik Eq. (9.34.3) prints
   $\frac{1}{\Gamma(L)} G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\; - ; L-1, 0\right)$
   (`Papers.arxiv_2202_05979.pdfBobCoherentPaperG`), omitting the outer chain-rule factor
   $\frac{1}{4\bar{\gamma}_B}$. The first line (`Papers.arxiv_2202_05979.pdfBobCoherent`) is the
   exact derivative of $F_B^C(\gamma)$ (`hasDerivAt_cdfBobCoherent`), integrates to $1$
   (`integral_Ioi_pdfBobCoherent`), and is used in the derivation of Proposition 1 Eq. (4)
   (`prop_pdfEveCoherent_eq_integral`). The amended identity is proved in
   `Papers.arxiv_2202_05979.pdfBobCoherent_eq_meijerG`, and the factor-$4\bar{\gamma}_B$
   discrepancy is proved in `Papers.arxiv_2202_05979.pdfBobCoherentPaperG_eq_four_mul`,
   `Papers.arxiv_2202_05979.pdfBobCoherent_ne_pdfBobCoherentPaperG`, and
   `Papers.arxiv_2202_05979.sectionIV_pdfBobCoherent_ne_paperG`.
3. **Cancellation of $\bar{\gamma}_E$ in the outer denominator of Proposition 3, Eq. (13)
   (`PLS_RIS_uncertainty.tex:195-203`, `arXiv:2202.05979v1`):**
   Eq. (13) prints an uncancelled factor of $\bar{\gamma}_E$ in the outer denominator
   $\frac{2}{\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}$
   (`Papers.arxiv_2202_05979.sopLowerCoherentPaper`) and also writes $\rho_E$ for $\bar{\gamma}_E$
   in the first $G_{3,3}^{2,3}$ argument on line 196. Evaluating the Appendix B integrals $I_1$ and
   $I_2$ (`Papers.arxiv_2202_05979.coherentIntegralI_eq_meijerG`) yields
   $I_i = \frac{4\bar{\gamma}_E}{R_i^\delta} G_{3,3}^{2,3}[\cdots]$, cancelling $\bar{\gamma}_E$ to
   produce `Papers.arxiv_2202_05979.sopLowerCoherent`, which agrees with `sopLowerIntegral`
   (`prop_sopLowerCoherent_eq_sopLowerIntegral`), Eq. (12) at $W = 0$
   (`sopCoherentSeries_zero_eq_sopLowerCoherent`), and Eq. (14) at $R_s = 1$
   (`sopLowerCoherent_one_eq_one_sub_pnzCoherent`). The discrepancy is formalized in
   `Papers.arxiv_2202_05979.one_sub_sopLowerCoherentPaper_eq_div`,
   `Papers.arxiv_2202_05979.sopLowerCoherentPaper_ne_sopLowerCoherent`, and
   `Papers.arxiv_2202_05979.sectionIV_sopLowerCoherentPaper_ne_sopLowerCoherent`.
4. **Scaling factor $L$ in Appendix C, Eqs. (26) and (29)
   (`PLS_RIS_uncertainty.tex:356,392`, `arXiv:2202.05979v1`):**
   When substituting $f_E^D(\gamma)$ from Proposition 2 Eq. (9) into the SOP and SOP lower-bound
   integrals, Eqs. (26) and (29) write
   $\gamma\!\left(1 + \frac{2}{\delta}, \frac{L R_i^\delta}{\bar{\gamma}_E} x\right)$ with $L$ in
   the numerator instead of $\gamma\!\left(1 + \frac{2}{\delta}, \frac{R_i^\delta}{L \bar{\gamma}_E} x\right)$
   from Eq. (9). In addition, Eq. (29) prints $L$ in the numerator of the outer prefactor
   $\frac{2L}{\bar{\gamma}_E \delta (R_2^2 - R_1^2)}$ instead of the denominator
   $\frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}$ from Eq. (9). Under the substitution
   $y = \frac{R_s x}{L \bar{\gamma}_B}$ in step $(b)$ (line 359), the factor $L$ cancels to yield
   $\frac{\bar{\gamma}_B R_i^\delta}{R_s \bar{\gamma}_E} y$ in Eqs. (27)–(28) and the closed forms
   of Proposition 4 Eqs. (15)–(16). The repaired integral identities (including the corrected
   $\frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}$ outer prefactor in Eq. (29)) are proved in
   `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_appendix_C_integral` and
   `Papers.arxiv_2202_05979.prop_sopLowerDiscrete_eq_appendix_C_integral`, and the integrand
   discrepancy is proved in `Papers.arxiv_2202_05979.appendixC_misprinted_integrand_ne_of_le`,
   `Papers.arxiv_2202_05979.appendixC_misprinted_integrand_ne`, and
   `Papers.arxiv_2202_05979.sectionIV_appendixC_misprinted_integrand_ne`.

This document records one refuted series identity (Section III.A, Proposition 3, Eq. 12) and three
repairable typographical scaling discrepancies in the compiled LaTeX source
`PLS_RIS_uncertainty.tex` of Long Kong, Steven Kisseleff, Symeon
Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci, *"On the Impacts of Phase Shifting Design
and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`.

---

### 1. [Refuted Key Result] Polynomial Truncation and Divergence of the Coherent SOP Series in Eq. (12)

* **Location**: Section III.A, Proposition 3, Eq. (12) (`PLS_RIS_uncertainty.tex:185`,
  `arXiv:2202.05979v1`).
* **Printed statement**:
  $$\mathcal{P}_{out}^C = 1 - \frac{2\bar{\gamma}_B}{R_s\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)(R_2^2-R_1^2)}\left[R_2^{2+\delta} \sum_{k=0}^\infty \frac{1}{k!}\left( \frac{-W}{4\bar{\gamma}_B }\right)^k G_{3,3}^{2,3} \left[ {\frac{R_2^\delta \bar{\gamma}_B}{\bar{\gamma}_E R_s}   \left| {\begin{array}{*{20}c}
		{0,-\frac{2}{\delta},k-L}   \\
		{L-1,0,-1-\frac{2}{\delta} }  \\
		\end{array}} \right.} \right] - R_1^{2+\delta} \sum_{k=0}^\infty \frac{1}{k!}\left( \frac{-W}{4\bar{\gamma}_B}\right)^k G_{3,3}^{2,3} \left[ {\frac{R_1^\delta\bar{\gamma}_B}{\bar{\gamma}_ER_s}   \left| {\begin{array}{*{20}c}
		{0,-\frac{2}{\delta},k-L}   \\
		{L-1,0,-1-\frac{2}{\delta} }  \\
		\end{array}} \right.} \right] \right].$$
* **Mathematical explanation**: In Appendix B, Eq. (21) (line 317), the authors define
  $\mathcal{P}_{out}^C = \int_0^\infty F_B^C(R_s \gamma + W) f_E^C(\gamma)\,d\gamma$,
  substitute $y = \frac{R_s \gamma + W}{4\bar{\gamma}_B}$, and apply Prudnikov–Brychkov–Marichev
  Vol. 3 Eq. (2.24.1.3) by expanding $G_{0,2}^{2,0}(y \mid -; L, 0)$ in a power series in $W$.
  The $k$-th Mellin-convolution integral involves $G_{0,2}^{2,0}(R_s \gamma / (4\bar{\gamma}_B)
  \mid -; L - k, 0)$ paired with $G_{1,3}^{2,1}(R_i^\delta \gamma / (4\bar{\gamma}_E) \mid
  -2/\delta; L - 1, 0, -1 - 2/\delta)$. This integral converges and evaluates via Gradshteyn–Ryzhik
  Eq. (7.811.1) only when $1 + (L - k) > 0$, i.e., $0 \le k \le L$. For every $k \ge L + 1$, the
  integrand diverges at $\gamma = 0^+$ and fails to be integrable on $(0, \infty)$
  (`Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt`), and the classical
  Mellin–Barnes upper pole set of $\Gamma(1 - (k - L) - u)$ collides with the lower pole set of
  $\Gamma(u)$ at $u = 0$ ($a_3 - b_2 = k - L \in \mathbb{Z}_{\ge 1}$), so contour separation fails
  (`Papers.arxiv_2202_05979.not_meijerGSeparated_sopCoherentTerm_of_lt`). Under canonical
  `Real.meijerG`, the $G_{3,3}^{2,3}$ summand vanishes identically
  (`Papers.arxiv_2202_05979.sopCoherentTerm_eq_zero_of_lt`), reducing the infinite series to a
  finite sum over $k \in \{0, \dots, L\}$
  (`Papers.arxiv_2202_05979.sopCoherentSeries_eq_sum_range`), i.e., a polynomial of degree $L$ in
  $W = 2^{R_t} - 1$ whose magnitude grows without bound as $R_t \to \infty$, whereas the defining
  SOP integral `sopIntegral` always lies in $[0, 1]$.
* **Formal disproof and retained valid results (`Papers/arxiv_2202_05979/CoherentPhase.lean`)**:
  * Universal disproof under all standing hypotheses: `Papers.arxiv_2202_05979.exists_sopCoherentSeries_ne_sopIntegral`
    proves that for every `ch : RISWiretapChannel` satisfying `ch.Positive` and every
    $\bar{\gamma}_B, \bar{\gamma}_E > 0$, there exists a target secrecy rate $R_t > 0$ at which
    `sopCoherentSeries` disagrees with `sopIntegral`.
  * Concrete benchmark disproof and non-vacuity witness:
    `Papers.arxiv_2202_05979.sectionIV_exists_sopCoherentSeries_ne_sopIntegral` instantiates the
    counterexample on `Papers.arxiv_2202_05979.sectionIVChannel` ($L = 8$, $R_1 = 1/10$,
    $R_2 = 1$, $\delta = 37/10$, $\bar{\gamma}_B = \bar{\gamma}_E = 1$), and
    `Papers.arxiv_2202_05979.sectionIVChannel_positive_witness` witnesses `sectionIVChannel.Positive`.
  * Termwise non-integrability and pole collision for $k > L$:
    `Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt` and
    `Papers.arxiv_2202_05979.not_meijerGSeparated_sopCoherentTerm_of_lt`.
  * Valid $k \le L$ termwise derivation and $W = 0$ specialization:
    `Papers.arxiv_2202_05979.sopCoherent_term_eq_integral` proves the Mellin-convolution identity
    for every $0 \le k \le L$, and `Papers.arxiv_2202_05979.sopCoherentSeries_zero_eq_sopLowerCoherent`
    proves that at $W = 0$ the series matches `sopLowerCoherent`.
  * Independent downstream results: All remaining analytical results (Proposition 3 Eqs. (13)–(14),
    Proposition 4 Eqs. (15)–(17), and all Section IV analytical asymptotics) are independent of
    Eq. (12) and are formalized in full.

---

### 2. Chain-Rule Scaling Factor $\frac{1}{4\bar{\gamma}_B}$ in Eq. (3)

* **Location**: Section II.B, Eq. (3) (lines 96–102 of `PLS_RIS_uncertainty.tex`,
  `arXiv:2202.05979v1`).
* **Printed statement**:
  $$f_B^C(\gamma) = \frac{1}{2^L \bar{\gamma}_B \Gamma(L)}
    \left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right)^{L-1}
    \mathbf{K}_{L-1}\left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right)
    = \frac{1}{\Gamma(L)} G_{0,2}^{2,0}\left[\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\;
      \begin{matrix} - \\ L-1, 0 \end{matrix}\right].$$
* **Discrepancy explanation**: By Gradshteyn–Ryzhik Eq. (9.34.3)
  (`Real.meijerG_zero_two_eq_besselK`), the second line (`Papers.arxiv_2202_05979.pdfBobCoherentPaperG`)
  equals $4\bar{\gamma}_B$ times the first line (`Papers.arxiv_2202_05979.pdfBobCoherent`),
  omitting the outer chain-rule factor $\frac{1}{4\bar{\gamma}_B}$ that arises when differentiating
  $F_B^C(\gamma)$ in Eq. (2) with respect to $\gamma$. The first line of Eq. (3) is the exact
  derivative of $F_B^C(\gamma)$ (`Papers.arxiv_2202_05979.hasDerivAt_cdfBobCoherent`), integrates
  to $1$ on $(0, \infty)$ (`Papers.arxiv_2202_05979.integral_Ioi_pdfBobCoherent`), and is the
  expression used by the authors when deriving Proposition 1 Eq. (4)
  (`Papers.arxiv_2202_05979.prop_pdfEveCoherent_eq_integral`).
* **Formal counterexample and amended statement (`Papers/arxiv_2202_05979/CoherentDistributions.lean`)**:
  * Amended identity: `Papers.arxiv_2202_05979.pdfBobCoherent_eq_meijerG` proves
    $f_B^C(\gamma) = \frac{1}{4\bar{\gamma}_B \Gamma(L)} G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\; - ; L-1, 0\right)$.
  * Discrepancy theorems: `Papers.arxiv_2202_05979.pdfBobCoherentPaperG_eq_four_mul`,
    `Papers.arxiv_2202_05979.pdfBobCoherent_ne_pdfBobCoherentPaperG`, and
    `Papers.arxiv_2202_05979.sectionIV_pdfBobCoherent_ne_paperG`.

---

### 3. Cancellation of $\bar{\gamma}_E$ in the Outer Denominator of Eq. (13)

* **Location**: Section III.A, Proposition 3, Eq. (13) (lines 195–203 of
  `PLS_RIS_uncertainty.tex`, `arXiv:2202.05979v1`) and Appendix B, Eqs. (22)–(24) (lines 322–345).
* **Printed statement**: Eq. (13) retains $\bar{\gamma}_E$ in the outer denominator
  $\frac{2}{\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)(R_2^2-R_1^2)}$ (and prints $\rho_E$ for
  $\bar{\gamma}_E$ in the first $G_{3,3}^{2,3}$ argument on line 196).
* **Discrepancy explanation**: Evaluating the Appendix B integrals $I_1$ and $I_2$ (Eqs. 23–24) via
  Gradshteyn–Ryzhik Eq. (7.811.1) (`Papers.arxiv_2202_05979.coherentIntegralI_eq_meijerG`) yields
  $I_i = \frac{4\bar{\gamma}_E}{R_i^\delta} G_{3,3}^{2,3}[\cdots]$, whose factor $4\bar{\gamma}_E$
  cancels $2\bar{\gamma}_E$ in the denominator of Eq. (22) to leave
  $\frac{2}{\delta \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}$.
* **Formal counterexample and amended statement (`Papers/arxiv_2202_05979/CoherentSecrecy.lean`)**:
  * Amended identity: `Papers.arxiv_2202_05979.prop_sopLowerCoherentDecomp_eq_sopLowerCoherent`
    proves equality with `Papers.arxiv_2202_05979.sopLowerCoherent`.
  * Discrepancy theorems: `Papers.arxiv_2202_05979.one_sub_sopLowerCoherentPaper_eq_div`,
    `Papers.arxiv_2202_05979.sopLowerCoherentPaper_ne_sopLowerCoherent`, and
    `Papers.arxiv_2202_05979.sectionIV_sopLowerCoherentPaper_ne_sopLowerCoherent`.

---

### 4. Scaling Factor $L$ in Appendix C Eqs. (26) and (29)

* **Location**: Appendix C, Eqs. (26) and (29) (lines 356 and 392 of `PLS_RIS_uncertainty.tex`,
  `arXiv:2202.05979v1`).
* **Printed statement**: When substituting $f_E^D(\gamma)$ from Proposition 2 Eq. (9) into the SOP
  and SOP lower-bound integrals, Eqs. (26) and (29) write
  $\gamma\!\left(1 + \frac{2}{\delta}, \frac{L R_i^\delta}{\bar{\gamma}_E} x\right)$ with $L$
  in the numerator instead of $\gamma\!\left(1 + \frac{2}{\delta}, \frac{R_i^\delta}{L \bar{\gamma}_E} x\right)$
  from Eq. (9). Additionally, Eq. (29) prints $L$ in the numerator of the outer prefactor
  $\frac{2L}{\bar{\gamma}_E \delta (R_2^2 - R_1^2)}$ instead of the denominator
  $\frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}$ from Eq. (9).
* **Discrepancy explanation**: In Eq. (9), the outer prefactor is
  $\frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}$ and the second argument of each lower
  incomplete Gamma function is $\frac{R_i^\delta}{L \bar{\gamma}_E} \gamma$. Under the change of
  variables $y = \frac{R_s x}{L \bar{\gamma}_B}$ in step $(b)$ (line 359), the factor $L$ cancels
  to produce $\frac{\bar{\gamma}_B R_i^\delta}{R_s \bar{\gamma}_E} y$ in Eqs. (27)–(28) and the
  final closed forms in Proposition 4 Eqs. (15)–(16).
* **Formal counterexample and amended statement (`Papers/arxiv_2202_05979/DiscreteSecrecy.lean`)**:
  * Repaired integral identities (using both the corrected incomplete-Gamma argument and the
    corrected $\frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}$ outer prefactor from Eq. (9)):
    `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_appendix_C_integral` and
    `Papers.arxiv_2202_05979.prop_sopLowerDiscrete_eq_appendix_C_integral`.
  * Discrepancy theorems: `Papers.arxiv_2202_05979.appendixC_misprinted_integrand_ne_of_le`,
    `Papers.arxiv_2202_05979.appendixC_misprinted_integrand_ne`, and
    `Papers.arxiv_2202_05979.sectionIV_appendixC_misprinted_integrand_ne`.

## Source & Attribution

* **Title**: On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems
* **Authors**: Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci
* **Copyright**: Copyright © 2022 Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2202.05979 (`arXiv:2202.05979v1`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International license (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2202_05979.lean` and `Papers/arxiv_2202_05979/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2202.05979v1`. Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

* **Proposition 3, Eq. (12) (`PLS_RIS_uncertainty.tex:185`, `arXiv:2202.05979v1`)**:
  Formalized counterexamples `Papers.arxiv_2202_05979.exists_sopCoherentSeries_ne_sopIntegral`
  (for every valid positive RIS wiretap channel `ch.Positive` and $\bar{\gamma}_B, \bar{\gamma}_E > 0$)
  and `Papers.arxiv_2202_05979.sectionIV_exists_sopCoherentSeries_ne_sopIntegral` (instantiated on
  `Papers.arxiv_2202_05979.sectionIVChannel`), accompanied by the standing-hypothesis non-vacuity
  witness `Papers.arxiv_2202_05979.sectionIVChannel_positive_witness`, the pole-collision
  result `Papers.arxiv_2202_05979.not_meijerGSeparated_sopCoherentTerm_of_lt`, and the
  Appendix B termwise non-integrability theorem
  `Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt`. See
  **Statement Discrepancies and Mathematical Notes** §1 below and
  `## Formalization Notes` §1 for the full mathematical explanation (the valid $k \le L$
  termwise Mellin-convolution derivation is retained in
  `Papers.arxiv_2202_05979.sopCoherent_term_eq_integral`, and the $W = 0$ specialization is proved in
  `Papers.arxiv_2202_05979.sopCoherentSeries_zero_eq_sopLowerCoherent`).
Independent downstream results: All remaining analytical results (Proposition 3 Eqs. (13)–(14),
Proposition 4 Eqs. (15)–(17), and all Section IV analytical asymptotics) are independent of
Eq. (12) and are formalized in full (Figures 1–2 in Section II and Figures 3–7 in Section IV
report empirical Monte-Carlo simulation plots).

## Mathematical Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s. Paper-independent Meijer $G$-function
identities are placed in reusable leaves under `PaperLib/Analysis/SpecialFunctions/MeijerG/`
(`Reductions.lean`, `ErdelyiKober.lean`, `LaplaceIncompleteGamma.lean`, `MellinConvolution.lean`).
Figures 1–2 (Section II) and Figures 3–7 (Section IV) present empirical Monte-Carlo simulation
plots validating the analytical formulas; all analytical statements and asymptotic tightness claims
in Sections I–IV and Appendices A–C are formally verified (with Eq. (12) refuted as documented
above).

* **Cascaded RIS channel model and discrete phase alphabet (`SystemModel.lean`)**: Formalizes the
  physical wiretap channel `Papers.arxiv_2202_05979.RISWiretapChannel` (instantiated on the
  Section IV benchmark `Papers.arxiv_2202_05979.sectionIVChannel`), the cascaded complex fading sum
  $\epsilon_L$, average and instantaneous SNRs (Eq. 1), the $Q$-bit quantized phase alphabet (Eq. 6),
  the annular HPPP distance-power $Y = d_{RE}^\delta$ density $f_Y$ (Appendix A Eq. 18), the
  instantaneous secrecy capacity $C_s$ (Eq. 11), and the general integral secrecy metrics
  (`Papers.arxiv_2202_05979.sopIntegral`, `Papers.arxiv_2202_05979.sopLowerIntegral`,
  `Papers.arxiv_2202_05979.pnzIntegral`).
* **Imperfect coherent phase-shifting SNR distributions (`CoherentDistributions.lean`)**: Formalizes
  Bob's SNR CDF, CCDF, and PDF in both modified Bessel $K_\nu$ and $G_{0,2}^{2,0}$ forms (Eqs. 2–3,
  with counterexample and repair for the missing $\frac{1}{4\bar{\gamma}_B}$ factor on the second
  line of Eq. 3), proves $(F_B^C)' = f_B^C$ and $\int_0^\infty f_B^C(\gamma)\,d\gamma = 1$, and
  derives Eve's SNR PDF and CDF in terms of $G_{1,3}^{2,1}$ and $G_{2,4}^{2,2}$ (Proposition 1,
  Eqs. 4–5) via marginal integration and $\int_0^\gamma f_E^C(t)\,dt = F_E^C(\gamma)$.
* **Coherent SOP series (`CoherentPhase.lean`) and lower bound / PNZ (`CoherentSecrecy.lean`)**:
  Formalizes Proposition 3 Eq. (12) (`Papers.arxiv_2202_05979.sopCoherentSeries`) with its valid
  $k \le L$ termwise integral derivation, $k > L$ pole-collision and non-integrability results, and
  disproof against `sopIntegral`; Proposition 3 Eq. (13) and Appendix B Eqs. (22)–(24)
  (`Papers.arxiv_2202_05979.sopLowerCoherent`, with counterexample and repair for the uncancelled
  $\bar{\gamma}_E$ denominator factor); and Proposition 3 Eq. (14) and Appendix B Eq. (25)
  (`Papers.arxiv_2202_05979.pnzCoherent`), together with direct integral derivations from
  `sopLowerIntegral` and `pnzIntegral`.
* **Random discrete phase-shifting SNR distributions (`DiscreteDistributions.lean`) and secrecy
  metrics (`DiscreteSecrecy.lean`)**: Formalizes Bob's and Eve's discrete-phase SNR PDFs and CDFs
  (Eqs. 7–10, Proposition 2, and Appendix A Eqs. 19–20), Proposition 4 (Eqs. 15–17) and Appendix C
  (Eqs. 26–29, including counterexample and repair for the $L$-scaling in Eqs. 26 and 29) for
  $\mathcal{P}_{\mathrm{out}}^D$, $\mathcal{P}_{\mathrm{out}}^{D,L}$, and
  $\mathcal{P}_{\mathrm{nz}}^D$ in terms of $G_{2,2}^{1,2}$, proves the exact exponential
  factorization $1 - \mathcal{P}_{\mathrm{out}}^D = \exp(-W/(L\bar{\gamma}_B))(1 - \mathcal{P}_{\mathrm{out}}^{D,L})$,
  verifies the $L$-invariance of $\mathcal{P}_{\mathrm{out}}^{D,L}$ and $\mathcal{P}_{\mathrm{nz}}^D$,
  and proves the three Section IV asymptotic tightness limits ($\bar{\gamma}_B \to \infty$,
  $R_t \to 0$, and $L \to \infty$).

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2202.05979v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I (Mathematical Functions and Notations) | `SystemModel.lean` | `Papers.arxiv_2202_05979.posPart`, `Papers.arxiv_2202_05979.posPart_eq_max_right` |
| Section II.A, Eq. (1) (System Model & Instantaneous SNR) | `SystemModel.lean` | `Papers.arxiv_2202_05979.RISWiretapChannel`, `Papers.arxiv_2202_05979.sectionIVChannel`, `Papers.arxiv_2202_05979.compositeFadingSum`, `Papers.arxiv_2202_05979.avgSNR`, `Papers.arxiv_2202_05979.instantaneousSNR`, `Papers.arxiv_2202_05979.instantaneousSNR_eq_avgSNR_mul` |
| Section II.B, Eqs. (2)–(3) (Bob's Coherent SNR CDF & PDF) | `CoherentDistributions.lean` | `Papers.arxiv_2202_05979.cdfBobCoherent`, `Papers.arxiv_2202_05979.ccdfBobCoherent`, `Papers.arxiv_2202_05979.pdfBobCoherent`, `Papers.arxiv_2202_05979.cdfBobCoherent_eq_meijerG`, `Papers.arxiv_2202_05979.pdfBobCoherent_eq_meijerG`, `Papers.arxiv_2202_05979.hasDerivAt_cdfBobCoherent`, `Papers.arxiv_2202_05979.integral_Ioi_pdfBobCoherent` |
| Section II.B, Proposition 1, Eqs. (4)–(5) (Eve's Coherent SNR PDF & CDF) | `CoherentDistributions.lean` | `Papers.arxiv_2202_05979.pdfEveCoherent`, `Papers.arxiv_2202_05979.cdfEveCoherent`, `Papers.arxiv_2202_05979.prop_pdfEveCoherent_eq_integral`, `Papers.arxiv_2202_05979.prop_cdfEveCoherent_eq_integral` |
| Section II.C, Eqs. (6)–(8) (Discrete Phase Set & Bob's Discrete SNR PDF/CDF) | `SystemModel.lean`, `DiscreteDistributions.lean` | `Papers.arxiv_2202_05979.discretePhaseShift`, `Papers.arxiv_2202_05979.discretePhaseSet`, `Papers.arxiv_2202_05979.pdfBobDiscrete`, `Papers.arxiv_2202_05979.cdfBobDiscrete`, `Papers.arxiv_2202_05979.hasDerivAt_cdfBobDiscrete`, `Papers.arxiv_2202_05979.integral_Ioi_pdfBobDiscrete` |
| Section II.C, Proposition 2, Eqs. (9)–(10) & Appendix A, Eqs. (18)–(20) (Eve's Discrete SNR PDF & CDF) | `SystemModel.lean`, `DiscreteDistributions.lean` | `Papers.arxiv_2202_05979.distPowerPDF`, `Papers.arxiv_2202_05979.integral_distPowerDensity`, `Papers.arxiv_2202_05979.pdfEveDiscrete`, `Papers.arxiv_2202_05979.cdfEveDiscrete`, `Papers.arxiv_2202_05979.prop_pdfEveDiscrete_eq_integral`, `Papers.arxiv_2202_05979.prop_cdfEveDiscrete_eq_integral`, `Papers.arxiv_2202_05979.hasDerivAt_cdfEveDiscrete` |
| Section III, Eq. (11) (Instantaneous Secrecy Capacity) | `SystemModel.lean` | `Papers.arxiv_2202_05979.secrecyCapacity`, `Papers.arxiv_2202_05979.secrecyCapacity_pos_iff`, `Papers.arxiv_2202_05979.secrecyCapacity_lt_iff`, `Papers.arxiv_2202_05979.sopIntegral`, `Papers.arxiv_2202_05979.sopLowerIntegral`, `Papers.arxiv_2202_05979.pnzIntegral` |
| Section III.A, Proposition 3, Eq. (12) & Appendix B, Eq. (21) (Coherent SOP Series — Refuted) | `CoherentPhase.lean` | `Papers.arxiv_2202_05979.sopCoherentTerm`, `Papers.arxiv_2202_05979.sopCoherentSeries`, `Papers.arxiv_2202_05979.sopCoherent_term_eq_integral`, `Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt`, `Papers.arxiv_2202_05979.exists_sopCoherentSeries_ne_sopIntegral`, `Papers.arxiv_2202_05979.sectionIV_exists_sopCoherentSeries_ne_sopIntegral`, `Papers.arxiv_2202_05979.sectionIVChannel_positive_witness` |
| Section III.A, Proposition 3, Eqs. (13)–(14) & Appendix B, Eqs. (22)–(25) (Coherent SOP Lower Bound & PNZ) | `CoherentSecrecy.lean` | `Papers.arxiv_2202_05979.coherentIntegralI`, `Papers.arxiv_2202_05979.coherentIntegralI_eq_meijerG`, `Papers.arxiv_2202_05979.sopLowerCoherent`, `Papers.arxiv_2202_05979.prop_sopLowerCoherentDecomp_eq_sopLowerCoherent`, `Papers.arxiv_2202_05979.prop_sopLowerCoherent_eq_sopLowerIntegral`, `Papers.arxiv_2202_05979.sopCoherentSeries_zero_eq_sopLowerCoherent`, `Papers.arxiv_2202_05979.pnzCoherent`, `Papers.arxiv_2202_05979.prop_pnzCoherent_eq_pnzIntegral`, `Papers.arxiv_2202_05979.sopLowerCoherent_one_add_pnzCoherent` |
| Section III.B, Proposition 4, Eqs. (15)–(17) & Appendix C, Eqs. (26)–(29) (Discrete Secrecy Metrics) | `DiscreteSecrecy.lean` | `Papers.arxiv_2202_05979.sopDiscrete`, `Papers.arxiv_2202_05979.sopLowerDiscrete`, `Papers.arxiv_2202_05979.pnzDiscrete`, `Papers.arxiv_2202_05979.discreteIntegralI_eq_exp_mul_meijerG`, `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_integral_I3_I4`, `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_sopIntegral`, `Papers.arxiv_2202_05979.prop_sopLowerDiscrete_eq_sopLowerIntegral`, `Papers.arxiv_2202_05979.prop_pnzDiscrete_eq_pnzIntegral` |
| Section IV (Analytical Comparisons & Asymptotic Regimes) | `DiscreteSecrecy.lean` | `Papers.arxiv_2202_05979.sopDiscrete_eq_one_sub_exp_mul`, `Papers.arxiv_2202_05979.sopDiscrete_at_W_zero_indep_of_L`, `Papers.arxiv_2202_05979.tendsto_exp_factor_atTop_gammaBarB`, `Papers.arxiv_2202_05979.tendsto_sopDiscrete_nhds_zero_Rt`, `Papers.arxiv_2202_05979.tendsto_sopDiscrete_atTop_L`, `Papers.arxiv_2202_05979.sectionIVChannel_discreteSecrecy_instantiation` |
