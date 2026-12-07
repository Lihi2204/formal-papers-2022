# Involutions of Bicomplex Numbers (`arXiv:2207.06636`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

# Statement Discrepancies & Formalization Notes (`arXiv:2207.06636`)

During the formalization of Pierre-Olivier Parisé, *Involutions of Bicomplex Numbers* (`arXiv:2207.06636`, `comm_Alg.tex`), five discrepancies were identified between the compiled LaTeX statements/formulas and the underlying mathematical identities. Each item below cites the compiled location in `comm_Alg.tex`, describes the discrepancy, and identifies both the compiling Lean counterexample and the amended statement.

## Source & Attribution

- **Title**: *Involutions of Bicomplex Numbers*
- **Author(s)**: Pierre-Olivier Parisé
- **Copyright**: Copyright © 2022 Pierre-Olivier Parisé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06636 (`arXiv:2207.06636v3`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, Cayley tables, and Euclidean reflection interpretations of Pierre-Olivier Parisé's *Involutions of Bicomplex Numbers* (`arXiv:2207.06636`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions, theorems, and instances live inside `namespace Papers.arxiv_2207_06636`. Five statement and formula discrepancies in the source preprint are documented in `## Formalization Notes`, together with compiling counterexamples and amended theorems.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2207_06636.lean](Papers/arxiv_2207_06636/) | Umbrella | Re-exports all paper modules and documents source correspondence |
| [Algebra.lean](Papers/arxiv_2207_06636/Algebra.lean) | Section 2 | `Bicomplex` (`Multicomplex ℝ 2`), units `i₁, i₂, j₁`, complex-pair and `ℝ⁴` coordinates, hyperbolic subalgebra `𝔻(j₁)`, orthogonal idempotents `e₁, e₂`, and idempotent invertibility (`not_isUnit_iff_idemComp_eq_zero`) |
| [Classification.lean](Papers/arxiv_2207_06636/Classification.lean) | Theorem 1 & Section 3 | `IsRealLinearMul`, `IsInvolution`, `IsNInvolution`, `sq_eq_neg_one_iff`, `eq_on_bicomplex_of_eq_on_units`, `map_signedImagUnits`, `map_signedHypUnits`, classification of the `8` bijective real-linear multiplicative maps and `6` involutions (`isInvolution_iff`, `card_isInvolution`), repaired idempotent formulas (`conj0_idem`–`pseudoConj7_idem`), `S₄` permutation embedding (`permOfBijective`, `nInvolutionEmbedding`), prime/odd/general `n`-involution classification (`order_of_primitive_isNInvolution`, `primitive_isNInvolution_witness`), and `8` `4`-involutions |
| [GroupAndInvertibility.lean](Papers/arxiv_2207_06636/GroupAndInvertibility.lean) | Section 4 & Tables 1–3 | Group `bicompConjGroup` of order `8`, non-closure of the `6` conjugates (`conjugates_not_closed_under_comp`), all `64` Cayley table identities, explicit isomorphism `rhoEquiv : bicompConjGroup ≃* DihedralGroup 4`, classification of all `9` proper subgroups (`proper_subgroup_classification`), norm product identities (`prod_conj0345_mem_hyperbolicSubalgebra`), repaired invertibility equivalences (`isUnit_tfae_four_conditions`, `invertibility_four_conditions_tfae`), and explicit inverse formulas |
| [Geometry.lean](Papers/arxiv_2207_06636/Geometry.lean) | Section 5 | Euclidean `ℝ⁴` hyperplane reflections `hyperplaneRefl` via `Submodule.reflection`, repaired Householder formula (`hyperplaneRefl_apply`), reflection decompositions for `†₁`–`†₅` and `‡₆, ‡₇`, and induced `O(4)` action (`orthogonalOfBijective`) |

## 1. Transposed idempotent expressions for $\dagger_4$ and $\dagger_5$

- **Source location**: `comm_Alg.tex`, Section 3, Theorem 9 (unlabelled, lines 323–335), items (5) and (6) (lines 331–332).
- **Note**: For $s = z_{\mathbf{e_1}}\mathbf{e_1} + z_{\mathbf{e_2}}\mathbf{e_2}$ with $z_{\mathbf{e_1}} = z_1 - z_2 \mathbf{i_1}$ and $z_{\mathbf{e_2}} = z_1 + z_2 \mathbf{i_1}$, items (5) and (6) state
  $$s^{\dagger_4} = \overline{z}_{\mathbf{e_1}}\mathbf{e_1} + z_{\mathbf{e_2}}\mathbf{e_2}, \qquad s^{\dagger_5} = z_{\mathbf{e_1}}\mathbf{e_1} + \overline{z}_{\mathbf{e_2}}\mathbf{e_2},$$
  which swaps $\dagger_4$ and $\dagger_5$ relative to Theorem 1 (, lines 159–160), Section 4 (lines 400 and 412–413), Section 5 (lines 515–523), and Table 2. Evaluating at $s = \mathbf{i_1}$ (where $z_{\mathbf{e_1}} = z_{\mathbf{e_2}} = \mathbf{i_1}$), Theorem 1(5) gives $\mathbf{i_1}^{\dagger_4} = -\mathbf{i_2}$, whereas $\overline{z}_{\mathbf{e_1}}\mathbf{e_1} + z_{\mathbf{e_2}}\mathbf{e_2} = (-\mathbf{i_1})\mathbf{e_1} + \mathbf{i_1}\mathbf{e_2} = \mathbf{i_2} \neq -\mathbf{i_2}$.
- **Lean counterexample & repair** (`Papers/arxiv_2207_06636/Classification.lean`):
  - Counterexample: `Papers.arxiv_2207_06636.errata_idem_conj4_conj5_counterexample`
  - Amended theorems: `Papers.arxiv_2207_06636.conj4_idem` ($s^{\dagger_4} = z_{\mathbf{e_1}}\mathbf{e_1} + \overline{z}_{\mathbf{e_2}}\mathbf{e_2}$) and `Papers.arxiv_2207_06636.conj5_idem` ($s^{\dagger_5} = \overline{z}_{\mathbf{e_1}}\mathbf{e_1} + z_{\mathbf{e_2}}\mathbf{e_2}$).

## 2. Fixed-point equation $\sigma^n = \sigma$ vs $\sigma^n = \mathrm{id}$ for $S_4$

- **Source location**: `comm_Alg.tex`, Section 3, paragraph preceding Lemma 10 (, line 339).
- **Note**: Line 339 defines an "$n$-involution" in $S_4$ by the condition $\sigma^n = \sigma$ rather than $\sigma^n = \mathrm{id}$ (the condition used in the proof of Lemma 10 at line 346 and in Corollary 11 at line 355). Under the literal condition $\sigma^2 = \sigma$, any element of the group $S_4$ must equal $\mathrm{id}$, whereas for the $2$-involution $\dagger_1$ of $\mathbb{BC}$, the induced permutation $\sigma_{\dagger_1} \in S_4$ swaps $\mathbf{i_2}$ and $-\mathbf{i_2}$ and therefore satisfies $\sigma_{\dagger_1}^2 = \mathrm{id} \neq \sigma_{\dagger_1}$.
- **Lean counterexample & repair** (`Papers/arxiv_2207_06636/Classification.lean`):
  - Counterexample: `Papers.arxiv_2207_06636.errata_s4_n_involution_counterexample`
  - Amended theorems: `Papers.arxiv_2207_06636.permOfBijective_pow_eq_one` ($\sigma_f^n = 1$) and `Papers.arxiv_2207_06636.nInvolutionEmbedding`.

## 3. Non-trivial $n$-involutions for even integers $n$ not equal to a power of $2$

- **Source location**: `comm_Alg.tex`, Section 3, Theorem 12 (unlabelled, lines 370–372).
- **Note**: The theorem states that for any integer $n \ge 2$ different from a power of $2$, there is no non-trivial $n$-involution ($f^n = \mathrm{id}$) for $\mathbb{BC}$. While Corollary 11 rules out non-trivial $p$-involutions for odd primes $p \ge 3$ (and hence for all odd integers $n \ge 3$), any map $f$ with $f^2 = \mathrm{id}$ automatically satisfies $f^{2k} = (f^2)^k = \mathrm{id}$ for every $k \ge 1$. Consequently, for every even integer $n \ge 2$ that is not a power of $2$ (such as $n = 6$), the five non-trivial $2$-involutions $\dagger_1, \dots, \dagger_5$ are non-trivial $n$-involutions (and when $4 \mid n$, such as $n = 12$, $\ddagger_6$ and $\ddagger_7$ are also $n$-involutions).
- **Lean counterexample & repairs** (`Papers/arxiv_2207_06636/Classification.lean`):
  - Counterexample & direct refutation: `Papers.arxiv_2207_06636.errata_six_involution_counterexample` (exhibiting `conj1` as a non-trivial $6$-involution) and `Papers.arxiv_2207_06636.errata_not_all_nonPowTwo_nInvolution_trivial`
  - Amended theorems: `Papers.arxiv_2207_06636.eq_id_of_isNInvolution_odd` (non-existence of non-trivial $n$-involutions for odd $n$), `Papers.arxiv_2207_06636.order_of_primitive_isNInvolution` (minimal period $n \ge 2$ of a primitive $n$-involution must be $2$ or $4$, witnessed by `Papers.arxiv_2207_06636.primitive_isNInvolution_witness`), and `Papers.arxiv_2207_06636.isNInvolution_iff_of_not_even` / `isNInvolution_iff_of_two_dvd_not_four_dvd` / `isNInvolution_iff_of_four_dvd` (complete classification of $n$-involutions for all $n \ge 1$).

## 4. Second invertibility product $s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5}$

- **Source location**: `comm_Alg.tex`, Section 4, display equation at line 467 and Theorem 15 (unlabelled, lines 470–482), second bullet (line 474).
- **Note**: Line 467 states $s^{\dagger_0} s^{\dagger_3} s^{\dagger_4} s^{\dagger_5} = |z_{\mathbf{e_1}}|^2 |z_{\mathbf{e_2}}|^2$, and line 474 asserts that $s \in \mathbb{BC}$ is invertible if and only if $s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5} \neq 0$. Expanding in idempotent coordinates gives
  $$s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5} = (z_{\mathbf{e_1}} \overline{z}_{\mathbf{e_1}} z_{\mathbf{e_1}} \overline{z}_{\mathbf{e_1}})\mathbf{e_1} + (z_{\mathbf{e_2}} \overline{z}_{\mathbf{e_2}} \overline{z}_{\mathbf{e_2}} z_{\mathbf{e_2}})\mathbf{e_2} = |z_{\mathbf{e_1}}|^4 \mathbf{e_1} + |z_{\mathbf{e_2}}|^4 \mathbf{e_2},$$
  which lies in the hyperbolic subalgebra $\mathbb{D}(\mathbf{j_1})$ rather than $\mathbb{R}$ when $|z_{\mathbf{e_1}}| \neq |z_{\mathbf{e_2}}|$. At the non-invertible idempotent $s = \mathbf{e_1}$ ($z_{\mathbf{e_1}} = 1, z_{\mathbf{e_2}} = 0$), we have $s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5} = \mathbf{e_1} \neq 0$ even though $s$ is not invertible. The sharp condition for the second bullet is that $s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5}$ is invertible in $\mathbb{BC}$ (equivalently in $\mathbb{D}(\mathbf{j_1})$), and when $s$ is invertible, the corresponding inverse formula $s^{-1} = (s^{\dagger_3} s^{\dagger_4} s^{\dagger_5})(s s^{\dagger_3} s^{\dagger_4} s^{\dagger_5})^{-1}$ holds in $\mathbb{BC}$.
- **Lean counterexample & repairs** (`Papers/arxiv_2207_06636/GroupAndInvertibility.lean`):
  - Counterexample & direct refutations: `Papers.arxiv_2207_06636.errata_invertibility_bullet2_counterexample`, `Papers.arxiv_2207_06636.errata_prod_conj0345_ne_real_norm`, and `Papers.arxiv_2207_06636.errata_not_invertible_iff_prod_conj0345_ne_zero`
  - Amended theorems: `Papers.arxiv_2207_06636.prod_conj0345_eq`, `Papers.arxiv_2207_06636.prod_conj0345_mem_hyperbolicSubalgebra`, `Papers.arxiv_2207_06636.isUnit_iff_prod_conj0345_isUnit`, `Papers.arxiv_2207_06636.isUnit_tfae_four_conditions`, `Papers.arxiv_2207_06636.invertibility_four_conditions_tfae`, and `Papers.arxiv_2207_06636.ringInverse_eq_conj0345`.

## 5. Missing factor of $2$ in the Householder hyperplane reflection formula

- **Source location**: `comm_Alg.tex`, Section 5, unnumbered display equation at line 513.
- **Note**: Line 513 defines the reflection across the hyperplane orthogonal to $\mathbf{a} \in \mathbb{R}^4 \setminus \{0\}$ by
  $$R_{\mathbf{a}}(\mathbf{s}) := \mathbf{s} - \frac{\mathbf{s} \cdot \mathbf{a}}{\mathbf{a} \cdot \mathbf{a}} \mathbf{a},$$
  omitting the factor of $2$ in the Householder reflection formula $\mathbf{s} - 2 \frac{\mathbf{s} \cdot \mathbf{a}}{\mathbf{a} \cdot \mathbf{a}} \mathbf{a}$ (the expression without $2$ is instead the orthogonal projection onto $\mathbf{a}^\perp$). For $\mathbf{a_4} = (0, 1, 1, 0)$ and $\mathbf{s} = (0, 1, 0, 0)$, line 513 evaluates to $(0, \tfrac{1}{2}, -\tfrac{1}{2}, 0)$ rather than $(0, 0, -1, 0)$ as stated at line 517.
- **Lean counterexample & repairs** (`Papers/arxiv_2207_06636/Geometry.lean`):
  - Counterexample: `Papers.arxiv_2207_06636.errata_reflection_formula_counterexample`
  - Amended definition & theorem: `Papers.arxiv_2207_06636.hyperplaneRefl` (defined via `Submodule.reflection`) and `Papers.arxiv_2207_06636.hyperplaneRefl_apply`.
