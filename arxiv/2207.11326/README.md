# On the Almkvist--Meurman Theorem for Bernoulli Polynomials (`arXiv:2207.11326`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ira M. Gessel's paper *"On the Almkvist--Meurman theorem for Bernoulli polynomials"*.

## Source & Attribution

- **Title**: On the Almkvist--Meurman theorem for Bernoulli polynomials
- **Author**: Ira M. Gessel
- **Publication**: *Integers* 23 (2023), Paper No. A14, 10 pp
- **arXiv**: [`arXiv:2207.11326v2`](https://arxiv.org/abs/2207.11326) (revised January 25, 2023)
- **Original Copyright & License**: Original paper copyright (c) 2022 Ira M. Gessel, distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- **Adaptation & Non-Endorsement**: Adapted (AI-generated Lean 4 formalization) by translating and formalizing the mathematical definitions, statements, and proofs in Lean 4; no endorsement by the original author is implied.

## Scope

All definitions, lemmas, propositions, and theorems in Sections 1--3 of `main.tex` (Vandiver's theorem, Theorem 1, Propositions 2--3, Lemmas 4--5, and Theorems 6--9) are formalized inside `namespace Papers.arxiv_2207_11326` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Three minor typographical slips in the source TeX (an exponent swap in Equation `(2)`, an omitted leading minus sign in the factored expression for $M_6(h, k)$ on line 224, and a missing $n > 0$ guard for even $n$ in Lemma 5(b) and Theorem 6(b)) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Structure & Source Mapping

| Source Location (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1, Hurwitz series & Stirling numbers (lines 125--130, 152--160); Section 3 (lines 424, 440--445) | `Papers/arxiv_2207_11326/HurwitzSeries.lean` | `IsHurwitzSeries`, `isHurwitzSeries_iff_mem_range_hurwitzSeries`, `IsHurwitzSeries.mul`, `IsHurwitzSeries.pow_div_factorial`, `IsHurwitzSeries.inv_of_constantCoeff_one`, `isHurwitzSeries_stirlingSecondPow`, `isHurwitzSeries_expQuotInt`, `isHurwitzSeries_altExpQuotInt` |
| Section 2, $p$-Hurwitz series & von Staudt--Clausen consequences (lines 358--363, 403--404) | `Papers/arxiv_2207_11326/PHurwitzSeries.lean` | `IsPIntegral`, `IsPHurwitzSeries`, `isHurwitzSeries_iff_forall_prime_isPHurwitzSeries`, `isPHurwitzSeries_prime_smul_rescale_bernoulli`, `isPHurwitzSeries_rescale_bernoulli_of_dvd`, `isPHurwitzSeries_rescale_bernoulli_sub` |
| Section 1, Eqs. `(2)`--`(5)`, Vandiver's theorem, Theorem 1 (, lines 94--173) | `Papers/arxiv_2207_11326/AlmkvistMeurman.lean` | `almkvistMeurman`, `almkvistMeurmanSeries_mul_exp_sub_one`, `isHurwitzSeries_almkvistMeurmanSeries`, `almkvistMeurman_bernoulli_mem_range_intCast`, `mem_vandiverPrimes_iff`, `vandiver_bernoulli_even`, `vandiver_bernoulli_even_eq`, `vandiver_bernoulli_odd_of_ne_one_or_even`, `vandiver_bernoulli_one_of_odd`, `almkvistMeurman_of_vandiver` |
| Section 1, Eq. `(9)`, Lemma 4, Lemma 5, Theorem 6 (, lines 278--325) | `Papers/arxiv_2207_11326/AlmkvistMeurmanPositivity.lean` | `signed_bernoulliFun_odd_pos`, `monotoneOn_signed_bernoulliFun_even`, `strictConcaveOn_signed_bernoulliFun_odd`, `shiftedBernoulliFun`, `shiftedBernoulliFun_odd_pos`, `shiftedBernoulliFun_even_pos`, `shiftedBernoulliFun_four_dvd_nonneg`, `almkvistMeurman_bernoulli_odd_pos`, `almkvistMeurman_bernoulli_even_pos`, `almkvistMeurman_bernoulli_four_dvd_nonneg` |
| Section 1, Propositions 2--3, Eqs. `(6)`--`(8)`, explicit $M_0$--$M_6$, Genocchi numbers, Theorem 6 (, lines 180--276, 316--325) | `Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean` | `almkvistMeurmanPoly`, `almkvistMeurmanPoly_isHomogeneous`, `almkvistMeurman_natCast_one`, `almkvistMeurman_sub_left`, `almkvistMeurman_add_left`, `almkvistMeurman_two` .. `almkvistMeurman_six`, `X_zero_dvd_almkvistMeurmanPoly` .. `sq_mul_sub_sq_dvd_almkvistMeurmanPoly`, `almkvistMeurmanSeries_one_mul_expGeomPos`, `almkvistMeurman_one_two_eq_genocchiNumber`, `almkvistMeurmanSeries_one_two_eq_genocchi`, `almkvistMeurman_odd_pos`, `almkvistMeurman_even_pos`, `almkvistMeurman_four_dvd_nonneg`, `almkvistMeurman_one_pos_of_one_lt`, `almkvistMeurman_one_pos_of_even`, `almkvistMeurman_one_two_eq_zero_of_odd` |
| Section 2, Eqs. `(10)`--`(15)`, Theorem 7, Theorem 8 (, lines 327--408) | `Papers/arxiv_2207_11326/GyGeneralization.lean` | `gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanCoeff`, `gyAlmkvistMeurmanCoeff_one`, `gyAlmkvistMeurmanSeries_one_eq_almkvistMeurmanSeries`, `factorial_mul_coeff_gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanSeries_isHurwitzSeries`, `gy_theorem_isHurwitzSeries`, `almkvistMeurman_of_gyAlmkvistMeurman`, `not_isPIntegral_gyAlmkvistMeurmanCoeff_add_pred`, `gyAlmkvistMeurmanSeries_isHurwitzSeries_iff` |
| Section 3, Eqs. `(16)`--`(17)`, Theorem 9 (lines 410--445) | `Papers/arxiv_2207_11326/FoxEulerTheorem.lean` | `eulerSeries`, `eulerSeries_mul_exp_add_one`, `rescale_eulerSeries_mul_exp_add_one`, `fox_euler_even`, `fox_euler_zero_of_even`, `fox_euler_odd`, `fox_euler_original` |

## Formalization Notes

The following minor typographical discrepancies were identified in `main.tex` (`arXiv:2207.11326`, revised January 25, 2023; published in *Integers* 23 (2023), Paper No. A14).

### 1. Exponent Order in Equation `(2)` (`\eqref{e-Mdef}`, line 97)

- **Source location**: `main.tex`, Section 1, line 97.
- **Discrepancy**: The polynomial sum defining $M_n(h, k)$ is printed as
  $$M_n(h, k) = k^n\bigl(B_n(h/k) - B_n\bigr) = \sum_{i=0}^{n-1} \binom{n}{i} B_i h^i k^{n-i}.$$
  Since $B_n(u) = \sum_{i=0}^n \binom{n}{i} B_i u^{n-i}$, multiplying $B_n(h/k) - B_n$ by $k^n$ gives $k^n (h/k)^{n-i} = h^{n-i} k^i$, so the summand has $h^{n-i} k^i$ rather than $h^i k^{n-i}$ (note that the explicit values $M_1(h, k) = h$, $M_2(h, k) = h^2 - hk$, etc., on lines 218--224 use the intended exponents $h^{n-i} k^i$).
- **Counterexample**: `Papers.arxiv_2207_11326.erratum_line97_exponent_swap` in `Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean` shows that at $n = 2, h = 1, k = 2$,
  $$2^2\bigl(B_2(1/2) - B_2\bigr) = -1 \ne 2 = \sum_{i=0}^{1} \binom{2}{i} B_i 1^i 2^{2-i}.$$
- **Repaired formalization**: `almkvistMeurman` and `almkvistMeurman_eq_mul_bernoulli_sub` in `Papers/arxiv_2207_11326/AlmkvistMeurman.lean`.

### 2. Omitted Minus Sign in Factored $M_6(h, k)$ (line 224)

- **Source location**: `main.tex`, Section 1, line 224.
- **Discrepancy**: The explicit formula for $M_6(h, k)$ is printed as
  $$M_6(h, k) = h^6 - 3 h^5 k + \tfrac{5}{2} h^4 k^2 - \tfrac{1}{2} h^2 k^4 = \tfrac{1}{2} h^2 (k - h)^2 (k^2 + 2hk - 2h^2).$$
  Expanding the right-hand side gives $-h^6 + 3 h^5 k - \tfrac{5}{2} h^4 k^2 + \tfrac{1}{2} h^2 k^4 = -M_6(h, k)$; a leading minus sign is omitted in the factored form.
- **Counterexample**: `Papers.arxiv_2207_11326.erratum_line224_six_factored_sign` in `Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean` shows that at $h = 1, k = 2$ ($k \ne 0$),
  $$M_6(1, 2) = -3 \ne 3 = \tfrac{1}{2} \cdot 1^2 (2 - 1)^2 (2^2 + 2 \cdot 1 \cdot 2 - 2 \cdot 1^2).$$
- **Repaired formalization**: `almkvistMeurman_six` and `almkvistMeurman_six_factored` in `Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean`.

### 3. Missing $n > 0$ Condition for Even $n$ in Lemma 5(b) (line 306) and Theorem 6(b) (line 322)

- **Source location**: `main.tex`, Section 1, Lemma 5 (, line 306) and Theorem 6 (, line 322).
- **Discrepancy**: Part (b) of Lemma 5 states that if $n$ is even then $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u)$ is positive for $0 < u < 1$, and part (b) of Theorem 6 states that if $n$ is even and $0 < h < k$ then $(-1)^{\lceil n/2 \rceil} M_n(h, k)$ is positive. When $n = 0$ (which is even), $\tilde{B}_0(u) = B_0(u) - B_0 = 1 - 1 = 0$ and $M_0(h, k) = 0$, so strict positivity requires $n > 0$ (corresponding to $m \ge 1$ for $n = 2m$ in Lemma 4(a)).
- **Counterexample**: `Papers.arxiv_2207_11326.erratum_line306_322_zero_index` in `Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean` verifies `Even 0` together with $\neg\bigl(0 < (-1)^{\lceil 0/2 \rceil} \tilde{B}_0(1/2)\bigr)$ and $\neg\bigl(0 < (-1)^{\lceil 0/2 \rceil} M_0(1, 2)\bigr)$.
- **Repaired formalization**: `shiftedBernoulliFun_even_pos` (`Papers/arxiv_2207_11326/AlmkvistMeurmanPositivity.lean`) and `almkvistMeurman_even_pos` (`Papers/arxiv_2207_11326/AlmkvistMeurmanProperties.lean`), both requiring `0 < n` (alongside `shiftedBernoulliFun_even_nonneg` for all even $n \ge 0$).
