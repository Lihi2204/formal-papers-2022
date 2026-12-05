# More infinite classes of APN-like Power Functions (`arXiv:2209.13456v1`)

Lean 4 formalization of Longjiang Qu and Kangquan Li, *More infinite classes of APN-like Power Functions* (`arXiv:2209.13456v1`, `2022-09-27`).

## Formalization Notes

Source: Longjiang Qu and Kangquan Li, *More infinite classes of APN-like Power Functions*, `arXiv:2209.13456v1` (`2022-09-27`; `More_APN-like_Power_Functions.tex`).

- **Explicit positivity bounds for power-function exponents (Theorems 3.1 and 3.2)**: In Section 3, the power-function exponents $d$ are implicitly taken to be positive integers. To make this convention explicit and prevent natural-number subtraction underflow (excluding degenerate cases with $d \le 0$, such as $m = 1, d = 0$ in Theorem 3.1(2) where $x^0 = 1$ is constant and not $0$-APN over $\mathbb{F}_4$, or $m = 0$ and $m = 1$ in Theorem 3.2), the formalized statements include the explicit positivity bounds ensuring $d > 0$:
  - $1 < m$ for Theorem 3.1(2) ($d = 2^{2m - 1} - 2^{m - 1} - 1$);
  - $0 < m$ for Theorem 3.2(1) ($d = 2^{2m} - 2^m - 1$);
  - $2 \le m$ for Theorems 3.2(2) ($d = 2^{2m - 1} - 2^{m - 1} - 1$) and 3.2(3) ($d = 2^{2m - 1} - 2^m - 1$).

## Source & Attribution

- **Title**: *More infinite classes of APN-like Power Functions*
- **Authors**: Longjiang Qu and Kangquan Li (College of Science, National University of Defense Technology, Changsha, China; Hunan Engineering Research Center of Commercial Cryptography Theory and Technology Innovation, Changsha, China)
- **Source**: `arXiv:2209.13456v1` ([https://arxiv.org/abs/2209.13456](https://arxiv.org/abs/2209.13456)), submitted `2022-09-27` (`More_APN-like_Power_Functions.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`2022`).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2209_13456.lean`, `Papers/arxiv_2209_13456/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `More_APN-like_Power_Functions.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Longjiang Qu, Kangquan Li, or any affiliated institution is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Namespace & Shared Carriers**: All paper-specific declarations live in `namespace Papers.arxiv_2209_13456` and are stated on the canonical shared carriers `Function.diffTableCount`, `Function.differentialUniformity`, and `Function.IsAPN` (`PaperLib.FieldTheory.Finite.DifferentialUniformity`), `Polynomial.dickson` (`Mathlib.RingTheory.Polynomial.Dickson`), `Polynomial.IsPermutation` (`PaperLib.FieldTheory.Finite.PermutationPolynomial`), and `ExpChar.frobeniusTrace` (`PaperLib.Algebra.CharP.ArtinSchreier`).
- **Coverage**: Formalizes all definitions, preliminary lemmas, remarks, propositions, and theorems in the compiled TeX source `More_APN-like_Power_Functions.tex` (Sections 1, 2, and 3):
  - **Section 1**: Characteristic-$2$ and power-function API for `Function.diffTableCount`, `Function.differentialUniformity`, and `Function.IsAPN`; definitions and power-function reductions for locally-APN (`IsLocallyAPN`), partial $x_0$-APN and $0$-APN (`IsPartialAPN`, `IsZeroAPN`), and Li–Qu–Wang–Li's permutation-free boomerang uniformity (`boomerangCount`, `boomerangUniformity`, Section 1), together with concrete positive and negative sanity witnesses on `GaloisField 2 2`.
  - **Section 2**: Dickson polynomial identities and permutation criteria over $\mathbb{F}_{2^n}$ and on the trace-one inverse set $T_1 = \{x \in \mathbb{F}_{2^m}^* \mid \mathrm{Tr}_m(x^{-1}) = 1\}$ (Lemma 2.1), characteristic-$2$ quadratic solvability (Lemma 2.2), and conjugate-root trace characterizations (Remark 2.3); the first locally-APN power family $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ over $\mathbb{F}_{2^{2m}}$ ($m$ even, $j > 0$, $\gcd(j, 2^m + 1) = 1$) (Theorem 2.4) together with its $0$-APN property, differential uniformity $2^m - 2$, and boomerang uniformity $2$ (Proposition 2.5); and the second (Niho-type) locally-APN power family $\mathcal{F}_2(x) = x^{(2^m - 1)j + 1}$ ($m$ even, $j = (2^m + 2) / 3$) (Theorem 2.6) together with its differential uniformity $2^m$ (Proposition 2.7), both instantiated on `GaloisField 2 8`.
  - **Section 3**: The three infinite classes of $0$-APN power functions over $\mathbb{F}_{2^{2m}}$ (Theorem 3.1) and the three infinite classes of $0$-APN power functions over $\mathbb{F}_{2^{2m + 1}}$ (Theorem 3.2) under the standing positivity bounds ensuring $d > 0$ ($1 < m$ for Theorem 3.1(2), $0 < m$ for Theorem 3.2(1), $2 \le m$ for Theorems 3.2(2) and 3.2(3)), together with concrete `GaloisField 2 n` instantiations on $\mathbb{F}_{2^4}$, $\mathbb{F}_{2^6}$, $\mathbb{F}_{2^7}$, and $\mathbb{F}_{2^8}$.
- **Formalization notes**: Explicit $d > 0$ positivity bounds in Theorems 3.1 and 3.2 are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | `More_APN-like_Power_Functions.tex` | Lean Module | Key Declarations (`namespace Papers.arxiv_2209_13456`) |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2209_13456` | Re-exports `Defs`, `Preliminaries`, `FirstClass`, `NihoClass`, `ZeroAPNEven`, `ZeroAPNOdd` |
| Section 1 (Introduction: differential uniformity, APN, locally-APN, partial $x_0$-APN, $0$-APN, boomerang uniformity) | Lines 108–197 | `Papers.arxiv_2209_13456.Defs` | `diffTableCount_pow_eq`, `differentialUniformity_pow_eq`, `isAPN_pow_iff`, `IsLocallyAPN`, `isLocallyAPN_of_isAPN`, `IsPartialAPN`, `isPartialAPN_pow_iff_one`, `IsZeroAPN`, `isZeroAPN_pow_iff`, `boomerangCount`, `boomerangUniformity`, `boomerangUniformity_pow_eq` |
| Section 2 Preliminaries (Lemma 2.1, Lemma 2.2, Remark 2.3) | Lines 232–259 | `Papers.arxiv_2209_13456.Preliminaries` | `dickson_one_eval_add_mul`, `dickson_one_eval_mul_sq`, `isPermutation_dickson_one_card_two_pow_iff`, `traceOneInvSet`, `subfieldTraceOneInvSet`, `bijOn_dickson_one_subfieldTraceOneInvSet_iff`, `bijOn_dickson_one_traceOneInvSet_iff`, `exists_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`, `exists_subfield_sq_add_mul_add_eq_zero_iff_frobeniusTrace_eq_zero`, `quadratic_trace_one_of_not_mem_subfield`, `quadratic_roots_of_trace_one` |
| Section 2 First Class (Theorem 2.4, Proposition 2.5) & Section 3 (line 620 observation that $\mathcal{F}_1$ is $0$-APN) | Lines 260–434, 620 | `Papers.arxiv_2209_13456.FirstClass` | `diffTableCount_pow_mul_two_pow_sub_one_le_two`, `isLocallyAPN_pow_mul_two_pow_sub_one`, `isZeroAPN_pow_mul_two_pow_sub_one`, `differentialUniformity_pow_mul_two_pow_sub_one`, `boomerangUniformity_pow_mul_two_pow_sub_one`, `boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one`, `not_isAPN_pow_mul_two_pow_sub_one`, `isLocallyAPN_galoisField_two_eight_pow_fifteen` |
| Section 2 Second Class (Theorem 2.6, Proposition 2.7 on differential uniformity of $\mathcal{F}_2$) | Lines 441–574 | `Papers.arxiv_2209_13456.NihoClass` | `coprime_niho_exponent`, `diffTableCount_pow_niho_le_two`, `isLocallyAPN_pow_niho`, `diffTableCount_pow_niho_zero`, `diffTableCount_pow_niho_one`, `differentialUniformity_pow_niho`, `not_isAPN_pow_niho`, `isLocallyAPN_galoisField_two_eight_pow_ninetyOne` |
| Section 3 Even-Dimension Classes (Theorem 3.1) | Lines 603–742 | `Papers.arxiv_2209_13456.ZeroAPNEven` | `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even`, `isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd`, `isZeroAPN_pow_alternating_of_even`, `isZeroAPN_pow_of_card_eq_two_pow_two_mul`, `isZeroAPN_galoisField_two_four_pow_three`, `isZeroAPN_galoisField_two_eight_pow_111`, `isZeroAPN_galoisField_two_six_pow_27`, `isZeroAPN_galoisField_two_eight_pow_51` |
| Section 3 Odd-Dimension Classes (Theorem 3.2) | Lines 745–836 | `Papers.arxiv_2209_13456.ZeroAPNOdd` | `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd`, `isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd`, `isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd`, `isZeroAPN_pow_of_card_eq_two_pow_two_mul_add_one`, `isZeroAPN_galoisField_two_seven_pow_55`, `isZeroAPN_galoisField_two_seven_pow_27`, `isZeroAPN_galoisField_two_seven_pow_23` |
