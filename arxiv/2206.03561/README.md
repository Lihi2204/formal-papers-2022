# Stability of a New Generalized Reciprocal Type Functional Equation (`arXiv:2206.03561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Idir Sadani**, *"Stability of a new generalized reciprocal type
functional equation"* (`arXiv:2206.03561`, `arXiv:2206.03561v1`).

## Mathematical Scope

All definitions, combinatorial and field-theoretic identities, general-solution characterizations,
Hyers–Ulam stability theorems in $\mathbb{R}^*$ and non-Archimedean fields, non-vacuous
witnesses, and counterexamples are formalized in Lean 4 (`Papers.arxiv_2206_03561`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorem axioms or open-conjecture assumptions.

Where statements in `arXiv:2206.03561v1` require side conditions (such as domain guarding,
$4 \nmid l$ or positivity of $f$, sign/contraction conditions, or positive arguments $t > 0$),
both explicit counterexamples to the unamended claims and the repaired theorems are proved; see
`## Formalization Notes` below for the full item-by-item summary.

## Module Architecture & Section Mapping

- [Papers/arxiv_2206_03561/](Papers/arxiv_2206_03561/):
  Standalone formalization directory containing the nine paper modules below.
- [Defs.lean](Papers/arxiv_2206_03561/Defs.lean) (`main.tex` Sections 1–3):
  Combinatorial binomial identities (`evenChooseTwoPowSum`, `two_mul_evenChooseTwoPowSum`,
  `sum_even_choose_two_pow_div`), rational reciprocal algebraic decompositions
  (`rationalRecip_eq_add_of_pow`, `rationalRecip_self_eq`), real and non-Archimedean fractional
  power definitions (`realRatPow`, `nonarchRatPow`), difference operators (`diffOpReal`,
  `diffOpNonarch`), functional equation predicates (`IsReciprocalEqReal`,
  `IsReciprocalEqNonarch`), diagonal scaling identities, and `piecewiseQuadWitness`.
- [GeneralSolution.lean](Papers/arxiv_2206_03561/GeneralSolution.lean) (`main.tex` Section 2, Theorem 1):
  Counterexamples and vacuity analysis for the unamended domain and diagonal-proof step
  (`counterexample_sec2_theo1_unrestricted_domain`, `counterexample_sec2_theo1_discontinuous`,
  `counterexample_sec2_theo1_vacuous_hypotheses`), together with the repaired characterization of
  continuous nowhere-zero solutions (`general_solution_eq0`, `general_solution_eq0_iff`) and
  non-vacuity witness (`general_solution_eq0_witness`).
- [RealStability.lean](Papers/arxiv_2206_03561/RealStability.lean) (`main.tex` Section 3, Theorem 2):
  Generalized Hyers–Ulam stability and forward-scaling stability in $\mathbb{R}^*$
  (`real_stability_general_of_not_four_dvd`, `real_stability_general_of_pos`,
  `real_stability_unique_of_ne_zero`, `real_stability_forward_of_not_four_dvd`,
  `real_stability_forward_of_pos`).
- [RealExamples.lean](Papers/arxiv_2206_03561/RealExamples.lean) (`main.tex` Section 3, Theorem 2):
  Non-vacuous stability witness (`piecewiseQuadWitness_stability_witness`) and uniqueness
  counterexample (`counterexample_sec3_theo1_vanishing`).
- [RealCorollaries.lean](Papers/arxiv_2206_03561/RealCorollaries.lean) (`main.tex` Section 3, Corollaries 1–4):
  Constant-bound stability (`real_stability_cor1_of_not_four_dvd`,
  `real_stability_cor1_of_pos`, `real_stability_cor1_const_witness`), negative-exponent
  counterexamples (`counterexample_cor2_neg_exponent`, `counterexample_cor3_neg_exponent`,
  `counterexample_cor4_neg_exponent`), repaired $\alpha \ne -l$ / $p + q \ne -l$ bounds
  (`real_stability_cor2_repaired`, `real_stability_cor2_repaired_of_pos`,
  `real_stability_cor2_gt`, `real_stability_cor3_repaired`, `real_stability_cor3_repaired_of_pos`,
  `real_stability_cor3_gt`, `real_stability_cor4_repaired`, `real_stability_cor4_repaired_of_pos`,
  `real_stability_cor4_gt`), and joint witness (`real_stability_cor2_4_witness`).
- [NonarchStability.lean](Papers/arxiv_2206_03561/NonarchStability.lean) (`main.tex` Section 4, Theorem 3):
  Non-Archimedean generalized Hyers–Ulam stability (`nonarch_stability_general_two`,
  `nonarch_stability_general`, `nonarch_stability_unique_of_ne_zero`,
  `nonarch_stability_unique_of_ne_zero_two`, `nonarch_stability_forward_two`,
  `nonarch_stability_forward`).
- [NonarchCorollaries.lean](Papers/arxiv_2206_03561/NonarchCorollaries.lean) (`main.tex` Section 4, Corollaries 5–9):
  Repaired non-Archimedean stability corollaries (`nonarch_stability_cor5_repaired`,
  `nonarch_stability_cor5_repaired_two`, `nonarch_stability_cor6_repaired`,
  `nonarch_stability_cor6_repaired_two`, `nonarch_stability_cor7_repaired`,
  `nonarch_stability_cor7_repaired_two`, `nonarch_stability_cor8_repaired`,
  `nonarch_stability_cor8_repaired_two`, `nonarch_stability_cor9_repaired`,
  `nonarch_stability_cor9_repaired_two`) and $\mathbb{Q}_3$ non-vacuity witnesses
  (`nonarch_stability_cor5_padic3_witness`, `nonarch_stability_cor6_8_padic3_witness`,
  `nonarch_stability_cor9_padic3_witness`).
- [NonarchExamples.lean](Papers/arxiv_2206_03561/NonarchExamples.lean) (`main.tex` Section 4):
  Non-vacuous $\mathbb{Q}_3$ stability witnesses (`nonarch_stability_padic3_witness`,
  `nonarch_stability_general_padic3_witness`, `nonarch_stability_forward_padic3_witness`) and
  explicit $\mathbb{Q}_2$ / $\mathbb{Q}_3$ counterexamples (`counterexample_theo2_vanishing_padic3`,
  `counterexample_theo2_uniqueness_padic3`, `counterexample_cor5_8_nonexistence_padic2`,
  `counterexample_cor5_padic2`, `counterexample_cor5_padic3`, `counterexample_cor6_padic`,
  `counterexample_cor8_padic`, `counterexample_cor9_vacuous_hypotheses`).
- [ConclusionEquation.lean](Papers/arxiv_2206_03561/ConclusionEquation.lean)
  (`main.tex` Section 5, Item 1 & Eq. (5.1)):
  Specializations of Eq. (1.10) to quadratic Eq. (1.2), quartic Eq. (1.5), corrected
  septic Eq. (1.6), and octic Eq. (1.8) functional equations (`eq0_l2_eq_reci2`,
  `eq0_l4_eq_reci5`, `eq0_l7_eq_reci6_corrected`, `eq0_l8_eq_reci7`), septic typo counterexample
  (`counterexample_sec1_reci6_typo`), Section 5 difference operator (`diffOpSec5`), functional
  equation (`IsReciprocalEqSec5`), same-sign and odd-degree global solutions
  (`conclusion_eqnp_solution`, `conclusion_eqnp_solution_of_odd`), and opposite-sign counterexample
  for even degree (`counterexample_sec5_eqnp_even`).

## Formalization Notes

Every compiled claim in `main.tex` (`arXiv:2206.03561v1`) is
formalized below; where literal unamended statements admit counterexamples, we record the
machine-checked counterexample alongside the repaired theorem:

1. **Section 2, Theorem 1 (`main.tex:129-142`, `arXiv:2206.03561v1`)**:
   - *Unrestricted denominator nonvanishing & $4 \mid l$*: For every $l \ge 1$ and $c \ne 0$
     ($c > 0$ or $4 \nmid l$), the candidate solution $f(x) = c / x^l$ fails
     $4 f(y)^{2/l} - f(x)^{2/l} \ne 0$ at $(x, y) = (1, 2)$
     (`counterexample_sec2_theo1_unrestricted_domain`), making the unguarded denominator hypothesis
     vacuous (`counterexample_sec2_theo1_vacuous_hypotheses`). Moreover, when $4 \mid l$, the
     exponent $2/l$ has an even reduced denominator, so real-valued fractional powers require
     $f(x) > 0$.
   - *Diagonal proof step & continuity*: The positive discontinuous function
     `discontinuousPowAbsWitness l` satisfies $f(x) > 0$ and the diagonal identity
     $f(3x) = 3^{-l} f(x)$ ($\Lambda_f(x, x) = 0$) everywhere on $\mathbb{R}^*$, yet neither solves
     Eq. (1.10) nor has the form $c / x^l$ (`counterexample_sec2_theo1_discontinuous`), showing
     that continuity and off-diagonal evaluations are essential beyond `main.tex:134-142`.
   - *Formalization*: `IsReciprocalEqReal` guards on well-defined denominators
     ($2x + y \ne 0$, $2x - y \ne 0$, $4 f(y)^{2/l} - f(x)^{2/l} \ne 0$), and
     `general_solution_eq0` / `general_solution_eq0_iff` characterize continuous nowhere-zero
     solutions under `¬ 4 ∣ l ∨ ∀ x, 0 < f x` (witnessed by `general_solution_eq0_witness`).
2. **Section 3, Theorem 2 (`main.tex:159-170`, `arXiv:2206.03561v1`)**:
   - *Diagonal nonvanishing, sign domain & uniqueness*: Evaluating $\Lambda(x, x)$ requires the
     diagonal denominator $3^l f(x)^2$ to be nonzero, hence $f(x) \ne 0$ everywhere (and
     $f(x) > 0$ when $4 \mid l$). Without restricting uniqueness to scaling-compatible or
     everywhere-nonzero reciprocal solutions, solutions vanishing on part of $\mathbb{R}^*$ violate
     uniqueness even when $l = 2$ (`counterexample_sec3_theo1_vanishing` in `RealExamples.lean`).
   - *Formalization*: `real_stability_general_of_not_four_dvd`, `real_stability_general_of_pos`,
     and `real_stability_unique_of_ne_zero` (`RealStability.lean`), with non-vacuity witness
     `piecewiseQuadWitness_stability_witness` (`RealExamples.lean`).
3. **Section 3, Corollaries 1–4 (`main.tex:226-282`, `arXiv:2206.03561v1`)**:
   - *Negative exponents & domain*: Like Section 3 Theorem 2, Corollaries 1–4
     require $f(x) \ne 0$ when $4 \nmid l$ and $f(x) > 0$ when $4 \mid l$. Moreover, in
     Corollaries 2–4, whenever $\alpha < -l$ (respectively $p + q < -l$), $3^{\alpha+l} - 1 < 0$,
     so the stated positive bound fails (`counterexample_cor2_neg_exponent`,
     `counterexample_cor3_neg_exponent`, `counterexample_cor4_neg_exponent`).
   - *Formalization*: Backward iteration yields the paper's exact denominator for $\alpha > -l$
     (`real_stability_cor2_gt`, `real_stability_cor3_gt`, `real_stability_cor4_gt`), while forward
     iteration covers $\alpha < -l$ with $|3^{\alpha+l} - 1|$ (`real_stability_cor2_repaired`,
     `real_stability_cor3_repaired`, `real_stability_cor4_repaired` and `_of_pos` variants).
4. **Section 4, Theorem 3 (`main.tex:288-298`, `arXiv:2206.03561v1`)**:
   - *Well-definedness, uniqueness & root extraction*: The source statement writes
     $g:\mathbb{A}^*\to\mathbb{B}$ for $f$ (`main.tex:291`) and includes an extra $|3^l|$ factor in
     Eq. (4.4) (`main.tex:302`), which yields the sharp exponent-$k$ supremum bound (validating the
     paper's shifted exponent-$(k+1)$ bound Eq. (4.3) because $|3|_B \le 1$). Well-definedness of
     $\Lambda(x, x)$ requires $\mathrm{char}(\mathbb{A}), \mathrm{char}(\mathbb{B}) \ne 3$ and
     $f(x) \ne 0$. Uniqueness fails both when vanishing solutions are permitted under all hypotheses
     (`counterexample_theo2_vanishing_padic3`) and at critical exponent $a = -l$ when Eq. (4.1)
     fails (`counterexample_theo2_uniqueness_padic3`). For general $l \ge 1$ in non-Archimedean
     fields, fractional powers use an explicit $l$-th root branch `root : B → B` (unneeded for
     $l = 2$, where only even powers occur).
   - *Formalization*: `nonarch_stability_general_two`, `nonarch_stability_general`,
     `nonarch_stability_unique_of_ne_zero`, and `nonarch_stability_unique_of_ne_zero_two`
     (`NonarchStability.lean`).
5. **Section 4, Corollary 5 (`main.tex:340-342`, `arXiv:2206.03561v1`)**:
   - *Constant error bound*: In every non-Archimedean field $\mathbb{B}$, $|3|_B \le 1$ violates
     Eq. (4.1) for constant $G(x, y) = \mu > 0$; backward iteration diverges in both $\mathbb{Q}_2$
     and $\mathbb{Q}_3$ (`counterexample_cor5_padic2`, `counterexample_cor5_padic3`), and no
     reciprocal solution within distance $1/8$ exists for $f \equiv 1$ in $\mathbb{Q}_2$
     (`counterexample_cor5_8_nonexistence_padic2`).
   - *Formalization*: Under $|3|_B < 1$, forward iteration gives
     $\|f(x) - g(x)\|_B \le \|3^l\|_B \mu \le \mu$ (`nonarch_stability_cor5_repaired`,
     `nonarch_stability_cor5_repaired_two`).
6. **Section 4, Corollaries 6–7 (`main.tex:345-361`, `arXiv:2206.03561v1`)**:
   - *Contraction condition, branch ordering & multiplicity $2$*: When $|3|_A = |3|_B = 1$ (e.g.,
     $\mathbb{Q}_2$), $a \ne -l$ does not imply Eq. (4.1) (`counterexample_cor6_padic`), and
     $f \equiv 1$ in $\mathbb{Q}_2$ refutes both Corollary 6 and Corollary 7
     (`counterexample_cor5_8_nonexistence_padic2`). Even when $|3|_A = |3|_B = 1/3$
     ($\mathbb{Q}_3$), backward iteration corresponds to $a < -l$ ($1 < \|3^l\|_B \|3\|_A^a$) and
     forward iteration to $a > -l$ ($\|3^l\|_B \|3\|_A^a < 1$), reversing the $a > -l$ / $a < -l$
     labels in `main.tex:347-348, 358-359`. Moreover, summing two equal terms gives real
     multiplicity $2$, not $|2|_B$.
   - *Formalization*: `nonarch_stability_cor6_repaired`, `nonarch_stability_cor7_repaired` (and `_two`
     specializations) state the sharp dichotomy $1 < \|3^l\|_B \|3\|_A^a$ vs.
     $\|3^l\|_B \|3\|_A^a < 1$ with real multiplicity $2$.
7. **Section 4, Corollary 8 (`main.tex:366-377`, `arXiv:2206.03561v1`)**:
   - *Multiplicity $3$ vs. $|3|_B$ & branch ordering*: Summing three equal terms gives real
     multiplicity $3$, not $|3|_B$, and the $a > -l$ / $a < -l$ branch labels in
     `main.tex:373-374` are similarly interchanged relative to backward vs. forward iteration. For
     $\mathbb{A} = \mathbb{Q}_2$, $\mathbb{B} = \mathbb{Q}_3$, $l = 1$, $a = 0$, $\mu = 1$, and
     $f \equiv 1$, no reciprocal solution exists within $|3|_3 = 1/3$ (`counterexample_cor8_padic`).
   - *Formalization*: `nonarch_stability_cor8_repaired` and `nonarch_stability_cor8_repaired_two`
     (`NonarchCorollaries.lean`).
8. **Section 4, Corollary 9 (`main.tex:383-395`, `arXiv:2206.03561v1`)**:
   - *Submultiplicativity at $t = 0$*: Setting $t = 0$ with $\alpha(0) > 0$ forces
     $1 \le \alpha(|3|^{-1})$, contradicting $|3^{-l}|_B \alpha(|3|^{-1}) < 1$ since
     $|3^{-l}|_B \ge 1$ (`counterexample_cor9_vacuous_hypotheses`).
   - *Formalization*: Restricting submultiplicativity to $t > 0$ restores consistency
     (`nonarch_stability_cor9_repaired`, `nonarch_stability_cor9_repaired_two`).
9. **Section 5, Item 1 & Eq. (5.1) (`main.tex:627-632`, `arXiv:2206.03561v1`)**:
   - *Specializations & septic typo*: `eq0_l2_eq_reci2`, `eq0_l4_eq_reci5`,
     `eq0_l7_eq_reci6_corrected`, and `eq0_l8_eq_reci7` verify Section 5 item 1 (`main.tex:629`).
     In Section 1 (`main.tex:107`), the septic equation Eq. (1.6) prints `128 S(x)` where
     Eq. (1.10) at $l = 7$ has `128 S(y)`, refuted on $S(x) = 1/x^7$ at $(2, 1)$ by
     `counterexample_sec1_reci6_typo`.
   - *Even degree sign condition*: For even $n \ge 2$ and $c > 0$, $f(x) = c / x^n$ fails
     Eq. (5.1) at opposite-sign pairs such as $(x, y) = (-1, 3)$
     (`counterexample_sec5_eqnp_even`). `conclusion_eqnp_solution` proves Eq. (5.1) on same-sign
     pairs ($x y > 0$) for all $n \ge 1$, $c > 0$, and `conclusion_eqnp_solution_of_odd` proves it
     globally on $\mathbb{R}^*$ when $n$ is odd (`ConclusionEquation.lean`).

## Source & Attribution

- **Title**: *Stability of a new generalized reciprocal type functional equation*
- **Author / Creator**: Idir Sadani
- **Source**: `arXiv:2206.03561` (`arXiv:2206.03561v1`), <https://arxiv.org/abs/2206.03561>
- **Copyright**: Copyright © 2022 Idir Sadani
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided in Section 5 of the Creative Commons Attribution 4.0
  International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>), the
  original work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated Lean 4 formalization adapted from the original
  LaTeX preprint (`main.tex`), translating definitions, theorem
  statements, and proofs into machine-checked Lean 4 code and recording mathematical clarifications
  and repaired side conditions in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original author is implied.
