# Some Identities on Degenerate $r$-Stirling Numbers via Boson Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taekyun Kim** and **Dae San Kim**, *"Some identities on degenerate $r$-Stirling numbers via boson operators"* (`arXiv:2207.09997v1`).

## Formalization Notes

Source: Taekyun Kim and Dae San Kim, *"Some identities on degenerate $r$-Stirling numbers via boson operators"*, `arXiv:2207.09997v1` (`main.tex`).

### 1. Typographical Discrepancies in Theorem 9 (`main.tex:383–389`)

#### Location in `arXiv:2207.09997v1`

Section 2, Theorem 9 (`main.tex:383–389`), together with the preceding display in Eq. (35) (`main.tex:360–377`).

#### Description of the Discrepancies

For $p, k \in \mathbb{Z}$ with $k \ge p \ge 0$ (under the standing assumptions $r \ge 0$ and $\lambda \in \mathbb{R}$), Theorem 9 (`main.tex:385–388`) prints the recurrence identity as

$$
{k + r \brace p + r}_{r, \lambda}
= \sum_{m = p}^{k} \left[
  \binom{k}{m} (-1)^{k - m} \langle 1 \rangle_{k - m, \lambda}
  \left({m + 1 + r \brace p + 1 + r}_{r, \lambda} - r {m + r \brace p + 1 + r}_{r, \lambda}\right)
  + \lambda k \binom{k - 1}{m} \langle 1 \rangle_{k - m - 1} (-1)^{k - m - 1}
    {m + 1 + 1 \brace p + 1 + r}_{r, \lambda}
\right].
$$

Comparing the second summand against the operator derivation in Eq. (35) (`main.tex:364, 370`) shows two typographical transcription discrepancies:

1. **Upper index in the second degenerate $r$-Stirling factor (`main.tex:387`)**: In `main.tex:370` and `main.tex:375`, the factor is written as ${m + 1 + r \brace p + 1 + r}_{r, \lambda}$ (after shifting $p \mapsto p + 1$), whereas `main.tex:387` prints $m + 1 + 1$ in place of $m + 1 + r$, giving ${m + 1 + 1 \brace p + 1 + r}_{r, \lambda}$.
2. **Missing degeneracy subscript on the rising factorial (`main.tex:375` and `main.tex:387`)**: In `main.tex:364` and `main.tex:370`, the rising factorial factor is the degenerate rising factorial $\langle 1 \rangle_{k - m - 1, \lambda}$, whereas `main.tex:375` and `main.tex:387` omit the subscript `, \lambda`, printing the ordinary rising factorial $\langle 1 \rangle_{k - m - 1}$.

(An intermediate step in Eq. (35) at `main.tex:373` also prints the outer upper summation limit as $r + 1$ instead of $k + 1$, which is immediately restored to $\sum_{p = 0}^{k}$ on the next line `main.tex:374`.)

#### Verified Counterexamples Under Standing Assumptions

Each discrepancy independently gives a counterexample to the literal printed equality at strictly positive parameters satisfying all standing and local assumptions of `arXiv:2207.09997v1` ($\lambda \in \mathbb{R}$, $r \in \mathbb{N}$, $p, k \in \mathbb{Z}$ with $k \ge p \ge 0$, and $k - m - 1 \ge 0$ on every nonzero summand):

- **`Papers.arxiv_2207_09997.theorem9_printed_upper_index_false`** ([`RecurrenceRelations.lean`](Papers/arxiv_2207_09997/RecurrenceRelations.lean)): At $r = 3$, $\lambda = 2 \in \mathbb{R}$, $k = 1$, and $p = 0$ (where the $m = 1$ second summand vanishes via $\binom{0}{1} = 0$ and the $m = 0$ summand has $k - m - 1 = 0$, so $\langle 1 \rangle_0 = \langle 1 \rangle_{0, 2} = 1$), the left-hand side equals ${4 \brace 3}_{3, 2} = 3$, whereas the literal printed right-hand side with upper index $m + 1 + 1 = 2$ evaluates to $1 \neq 3$.
- **`Papers.arxiv_2207_09997.theorem9_printed_nondegenerate_rising_false`** ([`RecurrenceRelations.lean`](Papers/arxiv_2207_09997/RecurrenceRelations.lean)): At $r = 1$ (where $m + 1 + 1 = m + 1 + r$ holds identically), $\lambda = 2 \in \mathbb{R}$, $k = 3$, and $p = 0$ (where the $m = 3$ second summand vanishes via $\binom{2}{3} = 0$ and $0 \le k - m - 1 \le 2$ for $0 \le m \le 2$), the left-hand side equals ${4 \brace 1}_{1, 2} = 3$, whereas replacing $\langle 1 \rangle_{k - m - 1, \lambda}$ by the nondegenerate rising factorial $\langle 1 \rangle_{k - m - 1}$ yields $-3 \neq 3$.

#### Amended Statement Formalized

Restoring $\langle 1 \rangle_{k - m - 1, \lambda}$ and ${m + 1 + r \brace p + 1 + r}_{r, \lambda}$ from `main.tex:364, 370` yields the identity

$$
{k + r \brace p + r}_{r, \lambda}
= \sum_{m = p}^{k} \left[
  \binom{k}{m} (-1)^{k - m} \langle 1 \rangle_{k - m, \lambda}
  \left({m + 1 + r \brace p + 1 + r}_{r, \lambda} - r {m + r \brace p + 1 + r}_{r, \lambda}\right)
  + \lambda k \binom{k - 1}{m} \langle 1 \rangle_{k - m - 1, \lambda} (-1)^{k - m - 1}
    {m + 1 + r \brace p + 1 + r}_{r, \lambda}
\right],
$$

which holds over every commutative ring $R$ for all $r \in \mathbb{N}$ and $p, k \in \mathbb{Z}$ with $k \ge p \ge 0$, proved in [`RecurrenceRelations.lean`](Papers/arxiv_2207_09997/RecurrenceRelations.lean) as `Papers.arxiv_2207_09997.degRStirlingSecond_eq_sum_succ` (along with the split-range form `degRStirlingSecond_eq_sum_succ_split` over $m \in [p, k - 1]$ and natural-indexed specialization `degRStirlingSecond_eq_sum_succ_nat`).

## Source & Attribution

- **Title**: *Some identities on degenerate r-stirling numbers via boson operators*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09997 (`arXiv:2207.09997v1` / `arXiv:2207.09997`); DOI: https://doi.org/10.1134/S1061920822040094; Published (`math.CO`, *Russian Journal of Mathematical Physics*, DOI `10.1134/S1061920822040094`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, polynomial basis expansions, formal power-series differential-operator identities, bosonic normal-ordering formulas, and recurrence relations in Sections 1 and 2 of `arXiv:2207.09997v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2207_09997` and are re-exported by [`Papers/arxiv_2207_09997.lean`](Papers/arxiv_2207_09997/).

Two typographical discrepancies in the printed display of Theorem 9 (`main.tex:387`) relative to its preceding operator derivation (`main.tex:364, 370`) are documented in `## Formalization Notes`, accompanied by compiling real counterexamples and the amended identity.

## Mathematical Carriers

- **Degenerate factorials and degenerate $r$-Stirling arrays**: Defined over arbitrary commutative rings $R$ (including $\mathbb{R}$ and $\mathbb{C}$), building on Mathlib's falling and rising Pochhammer polynomials (`descPochhammer`, `ascPochhammer`), Stirling numbers (`Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`), Broder's $r$-Stirling numbers of the second kind (`Nat.rStirlingSecond`), and Carlitz-type degenerate falling factorials and degenerate Stirling numbers of the second kind (`degenerateDescFactorial`, `degenerateDescPochhammer`, `degenerateStirlingSecond`). Integer-indexed binomial coefficients (`intChoose`) and integer-indexed $r$-Stirling families (`degRStirlingSecond`, `unsignedDegRStirlingFirst`, `degRStirlingFirst`) preserve exact integer arithmetic on shifted indices such as $m - 1$ and $m + r - 1$.
- **Formal power-series differential operators**: Realized directly on `PowerSeries R` ($R\llbracket X \rrbracket$, with explicit specializations to $\mathbb{C}\llbracket X \rrbracket$ and $\lambda \in \mathbb{R}$) via coordinate multiplication `psMulX R`, formal differentiation `psDeriv R` (`PowerSeries.derivative`), and the Euler operator `psEuler R` ($X D$) satisfying $D X - X D = 1$.
- **Boson operators and Fock space**: Operator degenerate falling factorials $(T)_{n, \lambda}$ (`algDegDescFactorial`) are defined via `Polynomial.aeval` in any associative $R$-algebra $B$. Every bosonic identity is proved for arbitrary pairs $a, a^+ \in B$ satisfying $a a^+ - a^+ a = 1$, and specialized without extra hypotheses both to the concrete bosonic Fock space `FockSpace` ($\bigoplus_{k \ge 0} \mathbb{C} |k\rangle$, with `bosonCreate`, `bosonAnnihilate`, and `bosonNumber` satisfying $a^+ |k\rangle = \sqrt{k + 1} |k + 1\rangle$, $a |k\rangle = \sqrt{k} |k - 1\rangle$, and $\hat{n} |k\rangle = k |k\rangle$) and to the universal one-mode Weyl algebra `WeylAlgebra R Unit` (using its universal Poincaré–Birkhoff–Witt basis for characteristic-free normal-ordering coefficient extraction).

## Section-to-Module Mapping

| Source section & items (`arXiv:2207.09997v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1, Eqs. (1)–(6), (10)–(14); Section 2, Eq. (20) | [`DegenerateRStirling.lean`](Papers/arxiv_2207_09997/DegenerateRStirling.lean) | `intChoose`, `degAscFactorial`, `degAscPochhammer`, `degStirlingFirst`, `unsignedDegStirlingFirstBase`, `rStirlingFirst`, `degRStirlingSecond`, `unsignedDegRStirlingFirst`, `degRStirlingFirst`, `shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond`, `shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst`, `shifted_descPochhammer_eq_sum_degRStirlingFirst`, `degRStirlingSecond_succ_recurrence`, `sum_degRStirlingSecond_mul_degRStirlingFirst`, `sum_degRStirlingFirst_mul_degRStirlingSecond` |
| Section 1, Eqs. (7)–(9), (9-1)–(9-2); Section 2, Eqs. (27)–(28), Lemma 8 (Eqs. (33)–(34)) | [`BosonOperators.lean`](Papers/arxiv_2207_09997/BosonOperators.lean) | `algDegDescFactorial`, `FockSpace`, `ket`, `bosonCreate`, `bosonAnnihilate`, `bosonNumber`, `bosonAnnihilate_mul_bosonCreate_sub`, `weylCreate`, `weylAnnihilate`, `weylNumber`, `psMulX`, `psDeriv`, `psEuler`, `psDeriv_mul_psMulX_sub`, `number_pow_eq_sum_stirlingSecond`, `algDegDescFactorial_number_eq_sum_degenerateStirlingSecond`, `create_pow_mul_algDegDescFactorial_number_add`, `number_mul_algDegDescFactorial_add_sub_one` |
| Section 2, Theorem 1 (Eqs. (15)–(18)), Corollary 2, Theorem 3 (Eqs. (21)–(22)), Theorem 4 (Eqs. (23)–(24)), Theorem 5 (Eqs. (25)–(26)), Theorem 6 (Eqs. (28)–(30)) | [`NormalOrdering.lean`](Papers/arxiv_2207_09997/NormalOrdering.lean) | `algDegDescFactorial_psEuler_X_pow_mul_eq_sum`, `algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc`, `algDegDescFactorial_number_mul_create_pow_eq_sum`, `algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc`, `X_pow_mul_psDeriv_pow_apply_eq_sum`, `create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst`, `create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc`, `algDegDescFactorial_psEuler_add_apply_eq_sum`, `algDegDescFactorial_number_add_eq_sum`, `bosonCreate_intertwining_and_normal_ordering` |
| Section 2, Theorem 7 (Eqs. (31)–(32)), Theorem 9 (Eqs. (35)–(36), repaired & counterexamples) | [`RecurrenceRelations.lean`](Papers/arxiv_2207_09997/RecurrenceRelations.lean) | `eq_of_sum_smul_weylCreate_pow_mul_weylAnnihilate_pow_eq`, `eq_of_sum_smul_algDegDescFactorial_weylNumber_add_eq`, `degRStirlingSecond_succ_eq_sum`, `degRStirlingSecond_eq_sum_succ`, `degRStirlingSecond_eq_sum_succ_split`, `theorem9_printed_upper_index_false`, `theorem9_printed_nondegenerate_rising_false` |
| Section 2, Theorem 10 (Eqs. (37)–(38)) & intended-domain verification | [`RecurrenceRelationsFirstKind.lean`](Papers/arxiv_2207_09997/RecurrenceRelationsFirstKind.lean) | `create_pow_succ_mul_annihilate_pow_succ_eq_sum_rec`, `signed_unsignedDegRStirlingFirst_succ_eq_sum`, `unsignedDegRStirlingFirst_succ_eq_sum`, `exists_intended_domain_witness` |
