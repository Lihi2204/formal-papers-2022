# A Generalization of Tepper's Identity (`arXiv:2205.04237`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mortaza Bayat and Hossein Teimoori Faal, *A Generalization of Tepper's Identity* (`arXiv:2205.04237v1`).

## Formalization Notes

This section records typographical omissions in intermediate display steps of Mortaza Bayat and Hossein Teimoori Faal, *A Generalization of Tepper's Identity* (`main.tex`, `arXiv:2205.04237v1`). None of these display typos affect the truth of the main theorems.

1. **Exponent index typo in Solution (a) (`main.tex`, lines 182 and 187)**:
   - **Printed formula**: The final term in the inclusion-exclusion expansion of $|A_1 \cup A_2 \cup \cdots \cup A_r|$ writes $(-1)^{n-1}|A_1 \cap A_2 \cdots \cap A_r|$ and $(-1)^{n-1}(r - r)^p$ instead of $(-1)^{r-1}$.
   - **Discrepancy & repair**: Since $r$ wagons are chosen, the alternating sign on the $r$-fold intersection is $(-1)^{r-1}$ (for $p \ge 1$ the term $(r - r)^p = 0$ vanishes identically, so the simplified sum ending at $(-1)^{r-2}\binom{r}{r-1}1^p$ on line 193 is unaffected). `Papers.arxiv_2205_04237.card_biUnion_emptyWagonSet` (`Papers/arxiv_2205_04237/CombinatorialMethod.lean`) uses the exact sign $(-1)^{k-1}$ for all $1 \le k \le r$.

2. **Omitted factors in Eq. (6) (`main.tex`, lines 258–266)**:
   - **Printed formula**:
     $$\sum_{k=0}^{n} (-1)^{k} \binom{n}{k} (x - k)^{n} = \sum_{j=0}^{n} x^{j} \left(\sum_{k=0}^{n} \binom{n}{k} (-k)^{n-j}\right).$$
   - **Note**: Expanding $(x - k)^n = \sum_{j=0}^n \binom{n}{j} x^j (-k)^{n-j}$ and multiplying by $(-1)^k \binom{n}{k}$ requires both $(-1)^k$ and $\binom{n}{j}$ on the right-hand side (as written in the subsequent display at lines 271–274, Eqs. (7) and (8)).
   - **Counterexample and formalization**: `Papers.arxiv_2205_04237.printed_equt5_counterexample` (`Papers/arxiv_2205_04237/TepperAndWilson.lean`) shows that at $n = 2$, $x = 1$, the left-hand side equals $2$ whereas the printed right-hand side equals $6$. `Papers.arxiv_2205_04237.tepper_binomial_expansion` proves the corrected identity.

3. **Omitted coefficients and dummy exponent in the proof display of Theorem 4.3 (`main.tex`, lines 387–395)**:
   - **Printed formula**: The first intermediate equality writes $\sum_{i=0}^{n} \left(\sum_{k=0}^{n} (-1)^{k} \binom{n}{k} (x - k)^{i}\right)$ without the polynomial coefficients $a_i$, and the second line writes $a_n \left(\sum_{k=0}^{n} (-1)^{k} \binom{n}{k} (x - k)^{i}\right)$ with the dummy variable $i$ instead of $n$.
   - **Counterexample and formalization**: `Papers.arxiv_2205_04237.printed_thm4_3_proof_display_counterexample` (`Papers/arxiv_2205_04237/GeneralizedTepper.lean`) shows that for $n = 1$, $P(x) = 2x + 3$, and $x = 0$, the left-hand side equals $2$ whereas the printed first intermediate sum equals $1$. `Papers.arxiv_2205_04237.generalized_tepper_identity` proves Theorem 4.3 with the coefficients $a_i$ restored.

## Source & Attribution

- **Title**: *A Generalization of Tepper's Identity*
- **Author(s)**: Mortaza Bayat, Hossein Teimoori Faal
- **Copyright**: Copyright © 2022 Mortaza Bayat, Hossein Teimoori Faal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04237 (`arXiv:2205.04237v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2205_04237.lean`: Root re-export module importing all three formalization modules.
- `Papers/arxiv_2205_04237/CombinatorialMethod.lean` (Section 2):
  - `emptyWagonSet`, `exactImageFinset`, `card_biUnion_emptyWagonSet`, `card_surjective_fin_eq`, `card_exactImageFinset_eq`, and `card_exactImageFinset_eq_of_pos`: inclusion-exclusion count of assignments of `p` passengers to `n` wagons occupying exactly `r` wagons (`Problem (a)` / `Solution (a)`, Eq. (3)).
  - `uniformOn_exactImageFinset` and `uniformOn_exactImageFinset_of_pos`: probability that `p` uniformly random particles hit exactly `r` of `n` receivers (`Remark 2.1`).
  - `alternating_choose_mul_pow_eq_zero` and `alternating_choose_mul_pow_self`: alternating binomial power sums for `1 ≤ p < n` and `1 ≤ p = n` (`Problem (b)` / `Solution (b)`, Eqs. (4) and (5)).
- `Papers/arxiv_2205_04237/TepperAndWilson.lean` (Sections 1 and 3):
  - `intro_binomial_cube` and `intro_tepper_cube`: third-row Pascal triangle identities from Section 1.
  - `tepper_binomial_expansion`, `alternating_choose_mul_neg_pow_eq_zero`, `alternating_choose_mul_neg_pow_self`, and `tepper_identity`: combinatorial proof of Tepper's identity `\sum_{k=0}^n (-1)^k \binom{n}{k} (x - k)^n = n!` (Eq. (1)).
  - `factorial_pred_eq_sum_choose_mul_pow`, `factorial_pred_modEq_sum_Icc`, `wilson_theorem_of_odd_prime`, and `wilson_theorem_zmod_of_odd_prime`: Wilson's theorem for odd primes (`Theorem 3.1`) deduced from Tepper's identity and Fermat's little theorem.
- `Papers/arxiv_2205_04237/GeneralizedTepper.lean` (Section 4):
  - `alternating_choose_mul_sub_pow_eq_zero` (`Lemma 4.1`, displaying Eq. (10)) and `alternating_choose_mul_poly_eval_eq_zero` (`Remark 4.2`, displaying Eq. (11)): vanishing of alternating finite differences for polynomials of degree `< n`.
  - `generalized_tepper_identity_of_natDegree_le` and `generalized_tepper_identity` (`Theorem 4.3`, displaying Eq. (12)): the Generalized Tepper's Identity `\sum_{k=0}^n (-1)^k \binom{n}{k} P(x - k) = a_n n!`.
  - `scaled_generalized_tepper_identity_of_natDegree_le`, `scaled_generalized_tepper_identity`, and `scaled_generalized_tepper_identity_real_pos`: unconditional proof of the scaled polynomial identity `\sum_{k=0}^n (-1)^k \binom{n}{k} P(x - l k) = a_n l^n n!` conjectured as Conjecture 4.5 (Eq. (13), `main.tex`, lines 416–425).

## Scope

- Every numbered definition, problem, remark, lemma, theorem, and Conjecture 4.5 from `main.tex` (`arXiv:2205.04237v1`) is formalized and proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Algebraic identities stated over `ℝ` in the preprint are formalized over an arbitrary commutative ring `R` (`[CommRing R]`), specializing directly to `ℝ` and `ℤ`.
- Minor typographical discrepancies in intermediate display steps of the preprint are recorded in `## Formalization Notes` (with compiling counterexamples for the false intermediate equations).
