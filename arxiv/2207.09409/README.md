# Turán Inequalities for Infinite Product Generating Functions (`arXiv:2207.09409`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bernhard Heim and Markus Neuhauser, *Turán Inequalities for Infinite
Product Generating Functions* (`arXiv:2207.09409v1`), proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers.

## Source & Attribution

- **Title**: *Turán Inequalities for Infinite Product Generating Functions*
- **Author(s)**: Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2023 Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09409v1 (`arXiv:2207.09409v1`); DOI: https://doi.org/10.1007/s11139-023-00763-9; The Ramanujan Journal (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, coefficient and Turán-polynomial identities,
  generating-series and infinite-product expansions, conditional and unconditional Proposition 4.1
  polynomial bounds, Theorems 1.1 and 1.2 (including repaired hypotheses documented in `README.md#formalization-notes`),
  the Laguerre/Skovgaard/Szegő Turán theorem for $\psi_1 = \mathrm{id}$, and the exact formulations
  of the three Section 5.2 open challenges (together with counterexamples for the unrestricted wording
  of Challenge 3).
  For the numerical tables and finite observations in Sections 1–2, Lean verifies: Table 1 in full
  ($1 \le d \le 18$, $1 \le n \le 14$), Table 2 for $1 \le d \le 9$ over $1 \le n \le 30$ (whereas
  the paper reports computer checks up to $10^3$–$10^5$), the $\sigma_d$ exception sets
  $E^{\sigma_1}$–$E^{\sigma_5}$ over $1 \le n \le 27$ together with $10$ explicit witnesses in
  $E^{\sigma_{20}}$, Table 3 for $(d, n) \in \{(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)\}$
  over all $x \in \mathbb{R}$ and $2 \le d \le 4, 2 \le n \le 8$ over $x \ge 0$ (the full $n \ge 2$
  case is Open Challenge 2, formalized as `challengeSmallDegPsiTuran`), and for $d = 5$ the two
  simple positive real zeros of $\Delta_3^{\psi_5}$ and $\Delta_4^{\psi_5}$ (Remark (b) / Figure 2)
  together with $\Delta_n^{\psi_5}(1) > 0$ for $5 \le n \le 30$.
  The open challenges in Section 5.2 (`challengePartitionLogConcave`,
  `challengePlanePartitionLogConcave`, `challengeSmallDegPsiTuran`, `challengeModZeroPsiTuranAtOne`)
  are formalized as `Prop` problem statements and equivalences rather than assumed results.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2207_09409.lean` | Public umbrella importing all nine modules of the formalization |
| `Papers/arxiv_2207_09409/Defs.lean` | `IsNormalizedArithFun`, `psiSeq`, `sigmaSeq`, `shiftedGenSeries`, `logGenSeries`, `MemClassD`, `HasStrongDomination`, `extremalClassDSeq`, `dZeroModZero`, `dZeroModOne`, `dZeroModTwo` |
| `Papers/arxiv_2207_09409/AssocPoly.lean` | Recurrence definition of `assocPoly`, `turanPoly`, `exceptionSet`, `eulerExp`, and positive-composition expansions |
| `Papers/arxiv_2207_09409/BasicFormulas.lean` | Low-degree formulas ($n \le 4$), top/bottom coefficients of $P_n^g$ and $\Delta_n^g$, and Section 3.3 special-case analyses ($n = 1, 2$) |
| `Papers/arxiv_2207_09409/GeneratingAndRecords.lean` | Analytic generating-series and infinite-product identities, finite exception-set checks (Table 1; Table 2 for $n \le 30$; $\sigma_d$ for $n \le 27$; Table 3 finite cases), and $d = 5$ simple-root results ($n = 3, 4$, Figure 2) |
| `Papers/arxiv_2207_09409/PropositionBounds.lean` | Lower bounds, conditional strong-domination bounds (`Proposition 4.1`), universal bounds for all `MemClassD g`, and `extremalClassDSeq` counterexamples |
| `Papers/arxiv_2207_09409/AsymptoticEstimates.lean` | Quantitative $\psi_1$ bounds, factorial estimates, exponential inequalities, and threshold extractions for $d_0(n, x, r)$ |
| `Papers/arxiv_2207_09409/TheoremOneTwoModZeroOne.lean` | Unconditional Theorem 1.2(i) ($n \equiv 0 \pmod{3}$, $n \ge 3$) and Theorem 1.2(ii) ($n \equiv 1 \pmod{3}$, $n \ge 4$) |
| `Papers/arxiv_2207_09409/MainTheorems.lean` | Unconditional Theorem 1.2(iii) ($n \equiv 2 \pmod{3}$, $n \ge 8$), unified Theorem 1.2 variants, repaired Theorem 1.1 ($x > 0$), $\sigma_d$ at $x = 1$, and $x = 0$ counterexamples |
| `Papers/arxiv_2207_09409/LaguerreAndChallenges.lean` | Laguerre identification $P_n^{\psi_1}(x) = \frac{x}{n} L_{n - 1}^{(1)}(-x)$, Skovgaard sum-of-squares, Szegő Turán positivity for $n \ge 2$, Section 5.1 discrepancy witnesses, and Section 5.2 challenges |

### Upstream `PaperLib` Contribution

* `PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Turan`: paper-independent generating
  series, Skovgaard's Laguerre Turán sum-of-squares identity, and Szegő's weighted Laguerre
  Turán inequality (`Polynomial.genLaguerreTuran_eq_sum`, `Polynomial.genLaguerre_one_weighted_turan_nonneg`).

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source
`HN_Turan_19072022.tex` (`arXiv:2207.09409v1`, published as
Bernhard Heim and Markus Neuhauser, *Turán Inequalities for Infinite Product Generating
Functions*, The Ramanujan Journal (2023), DOI `10.1007/s11139-023-00763-9`). Each entry is backed by a
compiled counterexample or witness in `Papers/arxiv_2207_09409/` on the canonical carriers
satisfying the paper's standing hypotheses.

### 1. Proposition 4.1 (Section 4.1, lines 626–666) requires strong domination for upper bounds

* **Compiled source statement**: Proposition 4.1 asserts that for every double sequence
  $g \in \mathbb{D}$ (i.e., `MemClassD g`, satisfying $g_d(1) = 1$ and
  $0 \le g_d(m) - m^d \le g_1(m)(m - 1)^{d - 1}$ for all $d, m \ge 1$), all $d \ge 1$, $n \ge 3$,
  and $x > 0$:
  * $P_n^{g_d}(x) \le 3^{(d - 1) n / 3} P_n^{g_1}(x)$ for $n \equiv 0 \pmod{3}$;
  * $P_n^{g_d}(x) \le (4 \cdot 3^{(n - 4) / 3})^{d - 1} P_n^{g_1}(x)$ for $n \equiv 1 \pmod{3}$;
  * $P_n^{g_d}(x) \le (2 \cdot 3^{(n - 2) / 3})^{d - 1} P_n^{g_1}(x)$ for $n \equiv 2 \pmod{3}$;
  * $P_n^{g_d}(x) \le \frac{(2 \cdot 3^{n'})^{d - 1}}{(n')!} x^{n' + 1} + (16 \cdot 3^{n' - 2})^{d - 1} P_n^{g_1}(x)$ for $n \equiv 2 \pmod{3}$, $n \ge 8$, $n' = (n - 2)/3$ (the refined $n \equiv 2 \pmod{3}$ upper bound).
* **Discrepancy**: The condition $0 \le g_d(m) - m^d \le g_1(m)(m - 1)^{d - 1}$ allows
  $g_d(m) = m^d + g_1(m)(m - 1)^{d - 1}$ (`extremalClassDSeq`), which grows like
  $m^d + m (m - 1)^{d - 1} \sim m^d + m^d = 2 m^d$ along $g_1(m) = m$ rather than $m^d$. Consequently,
  all four upper bounds fail in general on $\mathbb{D}$:
  * `Papers.arxiv_2207_09409.counterexample_mod_three_eq_zero_at_three` ($n = 3, d = 2, x = 1$:
    $49 / 6 > 39 / 6$), and `counterexample_mod_three_eq_zero_at_three_forall_d` ($n = 3$, every
    $d \ge 2$, $x = 2^{-(d + 1)}$);
  * `Papers.arxiv_2207_09409.counterexample_mod_three_eq_one_at_four` ($n = 4, d = 2, x = 1$:
    $433 / 24 > 292 / 24$);
  * `Papers.arxiv_2207_09409.counterexample_mod_three_eq_two_at_five` ($n = 5, d = 2, x = 1$:
    $4621 / 120 > 3006 / 120$);
  * `Papers.arxiv_2207_09409.counterexample_improve_at_eight_d_two` ($n = 8, d = 2, x = 1$:
    $12757249 / 40320 > 46337 / 280$) and `counterexample_improve_at_eight_d_three`
    ($n = 8, d = 3, x = 1$: $119631569 / 40320 > 93304 / 35$).
* **Formalized resolution** (`PropositionBounds.lean`, `TheoremOneTwoModZeroOne.lean`, `MainTheorems.lean`):
  1. Conditional Proposition 4.1 bounds are proved under the strong multiplicative domination
     hypothesis `HasStrongDomination g` ($g_d(m) \le g_1(m) m^{d - 1}$, satisfied by $\psi$ and
     $\sigma$): `eval_assocPoly_le_of_mod_three_eq_zero_of_strong`,
     `eval_assocPoly_le_of_mod_three_eq_one_of_strong`,
     `eval_assocPoly_le_of_mod_three_eq_two_of_strong`, and `eval_assocPoly_le_improve_of_strong`.
  2. Unconditional universal upper bounds for all `MemClassD g` are proved in
     `eval_assocPoly_le_psiSeq_add_decomp`, `eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct`,
     and `eval_assocPoly_le_improve_universal`, and used to prove Theorems 1.1 and 1.2
     unconditionally for every $g \in \mathbb{D}$.

### 2. Theorem 1.1 (Section 1, lines 292–307) & Abstract (lines 156–163): $x = 0$ endpoint

* **Compiled source statement**: Theorem 1.1(a) assumes $0 \le x < 2 - \frac{12}{n + 4}$ and
  Theorem 1.1(b) assumes $x \ge 0$ (for $n \not\equiv 2 \pmod{3}$), claiming that for $n \ge 6$,
  $\Delta_n^{g_d}(x) \ge 0$ for all sufficiently large $d$ if and only if $n \equiv 0 \pmod{3}$.
* **Discrepancy**: Because $P_n^{g_d}(0) = 0$ for $n \ge 1$, $\Delta_n^{g_d}(0) = 0 \ge 0$ holds
  identically for all $g$, $n$, and $d$ (`turanPoly_at_zero_nonneg_all`), including $n \not\equiv 0 \pmod{3}$.
* **Counterexample & repair** (`MainTheorems.lean`): `exists_counterexample_turan_at_zero` (witnessed
  at $g = \psi$, $n = 7$, $x = 0$) and `not_turan_eventually_nonneg_iff_at_zero` disprove the $0 \le x$
  formulation. Theorem 1.1 holds under $x > 0$ (`turan_eventually_nonneg_iff_mod_three_eq_zero` and
  `turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two`).

### 3. Abstract (line 167): missing $n \ge 2$ hypothesis for $\Delta_n^{\mathrm{id}}(x) \ge 0$

* **Compiled source statement**: Line 167 asserts "$\Delta_n^{\mathrm{id}}(x) \ge 0$ for all
  $x \ge 0$ and all $n$."
* **Discrepancy**: At $n = 1$, $\Delta_1^{\mathrm{id}}(x) = \frac{x}{2}(x - 2)$, which is strictly
  negative on $(0, 2)$ (`eval_turanPoly_psiSeq_one_at_one_neg`: $\Delta_1^{\psi_1}(1) = -1/2 < 0$).
  (Table 3 on line 438 correctly restricts to $n > 1$.)
* **Repair** (`LaguerreAndChallenges.lean`): `eval_turanPoly_psiSeq_one_nonneg` proves
  $\Delta_n^{\psi_1}(x) \ge 0$ for all $n \ge 2$ and $x \in \mathbb{R}$.

### 4. Section 3.3 (line 600): sign reversal in the $n = 2$ nonnegativity condition

* **Compiled source statement**: After writing $\Delta_2^{g_d}(x) = 0$ if $x = 0$ or
  $x^2 = 4 g_d(3) - 3 (g_d(2))^2$, line 600 states "We consider
  $4 g_d(3) - 3(g_d(2))^2 \ge 0$ and $x \neq 0$" and then specializes to $\psi_d$ and $\sigma_d$
  to conclude $\Delta_2^{\psi_d}(x) > 0$.
* **Discrepancy**: From Lemma 3.1 (line 531),
  $\Delta_2^{g}(x) = \frac{x^2}{12}(x^2 + 3 g(2)^2 - 4 g(3))$. Thus $\Delta_2^{g_d}(x) > 0$ for all
  $x \ne 0$ when $4 g_d(3) - 3 g_d(2)^2 \le 0$ (which holds for $\psi_2$:
  `four_mul_psiSeq_two_three_sub_lt_zero` gives $4 \psi_2(3) - 3 \psi_2(2)^2 = -12 < 0$), whereas
  $4 g_d(3) - 3 g_d(2)^2 > 0$ yields negative values at small $x \ne 0$
  (`exists_memClassD_turanPoly_two_neg` constructs $g \in \mathbb{D}$ with
  $4 g_1(3) - 3 g_1(2)^2 > 0$ and $\Delta_2^{g_1}(1) < 0$).
* **Repair** (`BasicFormulas.lean`): `eval_turanPoly_two_pos_of_nonneg` and
  `eval_turanPoly_two_eq_zero_iff` formalize the exact condition.

### 5. Section 5.1 (lines 847, 861–865, 869–871): typographical errors in Laguerre formulas

* **Line 847**: Prints "$\psi_1(n) = 1$" instead of $\psi_1(n) = n$ (`line 230`). With constant
  $g(n) = 1$, $P_2^g(1) = 1 \ne \frac{3}{2} = \frac{1}{2} L_1^{(1)}(-1)$
  (`assocPoly_const_one_two_ne_genLaguerre`).
* **Lines 861–865**: Prints Skovgaard's Laguerre Turán sum-of-squares identity with upper summation
  limit $n - 1$ and denominator factor $n$ instead of upper limit $n$ and denominator factor $n + 1$.
  At $\alpha = 1, n = 1, x = 1$, `(genLaguerreTuran ℝ 1 1).eval 1 = 1 / 2 ≠ 1`
  (`genLaguerreTuran_one_one_at_one_ne_trunc_sum`); the corrected identity is proved in
  `PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Turan` (`Polynomial.genLaguerreTuran_eq_sum`).
* **Lines 869–871**: Omits the factor $x^2$ on the right-hand side of the expression for
  $\Delta_n^{\psi_1}(x)$ (`turanPoly_psiSeq_one_two_at_two_ne_unweighted_genLaguerre`: at $n = 2,
  x = 2$, $4 / 3 \ne 1 / 3$). The exact weighted identity is proved in
  `eval_turanPoly_psiSeq_one_eq_weighted_genLaguerre`.

### 6. Section 5.2.3 (lines 892–893): Challenge 3 missing specialization $x = 1$

* **Compiled source statement**: Lines 892–893 ask to "Prove that $\Delta_n^{\psi_d}(x) \ge 0$ for
  all $n \equiv 0 \pmod{3}$ and all $d \in \mathbb{N}$," omitting $x = 1$ (contrast line 831 and
  Remark (b) / Figure 2, which consider $x = 1$ and positive roots at $d = 5$).
* **Discrepancy & counterexamples** (`LaguerreAndChallenges.lean`): For unrestricted $x \in \mathbb{R}$
  (and even $x > 0$), $\Delta_n^{\psi_5}(x)$ takes strictly negative values at $n \equiv 0 \pmod{3}$:
  `eval_turanPoly_psiSeq_five_three_at_five_neg` ($\Delta_3^{\psi_5}(5) = -2105375 / 144 < 0$) and
  `eval_turanPoly_psiSeq_five_six_at_quarter_neg` ($\Delta_6^{\psi_5}(1 / 4) < 0$), yielding
  `not_forall_turanPoly_psiSeq_mod_zero_nonneg` and
  `not_forall_turanPoly_psiSeq_mod_zero_ge_six_nonneg`.
* **Formulation** (`LaguerreAndChallenges.lean`): The intended open problem at $x = 1$ is formalized as
  `challengeModZeroPsiTuranAtOne` (and verified at $d = 1$ in `challengeModZeroPsiTuranAtOne_one`).
