# An Infinite Family of 0-APN Monomials with Two Parameters (`arXiv:2211.13485v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, observations,
corollaries, and theorems of **Nikolay Kaleyski, Kjetil Nesheim, and Pantelimon Stănică**,
*"An infinite family of 0-APN monomials with two parameters"* (`arXiv:2211.13485v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An infinite family of 0-APN monomials with two parameters*
- **Author(s)**: Nikolay Kaleyski, Kjetil Nesheim, Pantelimon Stănică
- **Copyright**: Copyright © 2022 Nikolay Kaleyski, Kjetil Nesheim, Pantelimon Stănică (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13485 (`arXiv:2211.13485v2`, submitted 2022-11-24; arXiv `math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2211.13485.lean` and `Papers/arxiv-2211.13485/*.lean`) and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Sections 2, 3, and 4 of `arXiv:2211.13485v2` are formalized over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`GaloisField 2 n`, `FiniteField.univariatePoly`, `FiniteField.algebraicDegree`, `Function.diffTableCount`, `Function.differentialUniformity`, `Function.IsAPN`, `Function.IsCCZEquiv`, `IntermediateField.frobeniusPow`, `ZMod.cyclotomicCoset`, `Nat.popcount`, `Finset.equivBitIndices`, and `Polynomial.IsPermutation`). In addition, for the Dobbertin family (Theorem 4.14 in Section 4.6, where the preprint proves direct $2$-cyclotomic coset non-membership and reports computer checks up to $n \le 200$ for the inverse branch), `Dobbertin.lean` proves full cyclotomic non-equivalence (`¬ IsCyclotomicEquivalent (5 * t) (dobbertinExp t) (expFamily l k)`) for all $t > 2$ and $\gcd(k, 5t) \le 2$, including an unconditional proof for the odd-$t$ Dobbertin inverse via an explicit binary inverse formula and a mod-$t$ fiber-drop argument. Similarly, `WelchKasami.lean` and `KasamiInverse.lean` prove full cyclotomic non-equivalence (`¬ IsCyclotomicEquivalent n (kasamiExp t) (expFamily l i)`) for all $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and $\gcd(i, n) \le 2$.
- **Computational experiment boundary**: Section 5 (Table 2) reports empirical *Magma* timings and exhaustive search output over $3 \le l \le 9$, $1 \le i \le 8$, and $2 \le n \le 100$ (with incomplete cells due to hardware memory/time limits) and states no mathematical theorem beyond the Section 2–4 theory; concrete APN and cyclotomic-equivalence witnesses are proved algebraically in `ZeroAPN.lean`, `ExponentWeights.lean`, `WelchKasami.lean`, `KasamiInverse.lean`, `Niho.lean`, and `Dobbertin.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2211_13485` and are re-exported by `Papers/arxiv-2211.13485.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2211.13485/Defs.lean` | Power functions `monomialFun`, unique univariate polynomial representation via `FiniteField.univariatePoly` (`existsUnique_univariate_poly`, `univariatePoly_monomialFun`), monomial `FiniteField.algebraicDegree` (`algebraicDegree_monomialFun`), characteristic-two `Function.diffTableCount`, `Function.differentialUniformity` (evenness and $\Delta(F) \ge 2$), `Function.IsAPN`, `IsPointAPN`, `IsZeroAPN` (`isAPN_iff_forall_isPointAPN`, `isZeroAPN_of_isAPN`, `isZeroAPN_monomialFun_iff`), two-parameter exponents `expFamily` ($e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$), and classical APN exponents (`goldExp`, `kasamiExp`, `welchExp`, `evenNihoExp`, `oddNihoExp`, `inverseExp`, `dobbertinExp`). |
| `Papers/arxiv-2211.13485/Equivalence.lean` | $2$-cyclotomic coset relation `InSameCyclotomicCoset` and Hamming-weight invariance (`InSameCyclotomicCoset.popcount_mod_eq`), `IsCyclotomicEquivalent`, lift to Carlet–Charpin–Zinoviev equivalence `Function.IsCCZEquiv` (`IsCyclotomicEquivalent.isCCZEquiv`), and differential-uniformity and APN invariance (`IsCyclotomicEquivalent.differentialUniformity_eq`, `IsCyclotomicEquivalent.isAPN_iff`). |
| `Papers/arxiv-2211.13485/ZeroAPN.lean` | Monomial $1$-APN $\implies$ $0$-APN (`isZeroAPN_monomialFun_of_isPointAPN_one`, `isAPN_monomialFun_iff_isPointAPN_one`), power-set derivative expansion and Frobenius telescoping (`pow_expFamily_add_add_one_pow_add_one`, `frobenius_step_expFamily`), Theorem 3.2 (`isZeroAPN_expFamily`), Corollary 3.4 & Remark 3.5 (`corCascade_mem_frobeniusPow`, `isZeroAPN_of_forall_coprime`, `isZeroAPN_expFamily_iff_forall_gcd`, `isZeroAPN_expFamily_one_iff`) and $l = 1$ counterexample, infinite $0$-APN dimensions (`infinite_zeroAPN_dimensions`), $e(3, 2) = 21 \iff 6 \nmid n$ (`isZeroAPN_expFamily_three_two_iff`), indicator monomials (`isZeroAPN_monomialFun_of_two_pow_sub_one_dvd`, `not_isAPN_monomialFun_of_two_pow_sub_one_dvd`), and Proposition 3.7 (`gcd_expFamily_two_pow_sub_one`, `bijective_monomialFun_expFamily_iff`, `three_to_one_monomialFun_expFamily_iff`). |
| `Papers/arxiv-2211.13485/ExponentWeights.lean` | Lemma 4.1 (`image_mod_eq_of_sum_two_pow_modEq`), $2$-/$3$-/$4$-multiset power-of-two compression over `ZMod n` (`four_multiset_two_pow_sum_modEq_iff`), Observation 4.2 (`popcount_expFamily_mod_eq`) and counterexample, Lemma 4.3 (`isCyclotomicEquivalent_expFamily_even`, `isCyclotomicEquivalent_expFamily_odd`), Lemma 4.4 (`popcount_expFamily_two_mul_lt`, `popcount_expFamily_half_add`, `popcount_expFamily_add_two_mul`, `expFamily_three_half_add_modEq`), Observation 4.5 (`equivBitIndices_two_pow_sub_one_sub`, `equivBitIndices_neg_zmod_val`), Table 1 algebraic degrees via `FiniteField.algebraicDegree`, and Section 4.1 Gold/Inverse/Gold-inverse identities (`goldExp_eq_expFamily`, `inverseExp_eq_expFamily`, `goldExp_mul_expFamily_eq_one`). |
| `Papers/arxiv-2211.13485/WelchKasami.lean` | Welch coprimality (`coprime_welchExp_two_pow_sub_one`), Theorem 4.6 (`not_inSameCyclotomicCoset_welchExp`), Theorem 4.7 (`not_mem_cyclotomicCoset_welchExp_inv`, `welchExp_inv_ne_expFamily`), full Welch cyclotomic inequivalence (`not_isCyclotomicEquivalent_welchExp`), Theorem 4.8 (`not_inSameCyclotomicCoset_kasamiExp`, `not_kasamiExp_modEq_expFamily`, `not_inSameCyclotomicCoset_kasamiExp_all`), and $t \in \{1, 2\}$, $n \in \{3, 5\}$ witnesses. |
| `Papers/arxiv-2211.13485/KasamiInverse.lean` | Odd-$n$ Kasami coprimality (`coprime_kasamiExp_two_pow_sub_one`), $t \in \{1, n-1\}$ inverse coset witnesses via $e((n+1)/2, 2)$ (`kasamiExp_one_inv_mem_cyclotomicCoset`, `kasamiExp_sub_one_inv_mem_cyclotomicCoset`, `cyclotomicCoset_kasamiExp_one_inv_eq`), Theorem 4.9 (`not_mem_cyclotomicCoset_kasamiExp_inv`, `exists_expFamily_mem_cyclotomicCoset_kasamiExp_inv_iff`), full Kasami cyclotomic inequivalence for $t > 2$, $2t < n$, $\gcd(i, n) \le 2$ (`not_isCyclotomicEquivalent_kasamiExp`), and $n = 4, 5$ boundary witnesses and counterexamples. |
| `Papers/arxiv-2211.13485/Niho.lean` | Trinomial product congruences (`evenNihoExp_mul_trinomial_modEq`, `oddNihoExp_mul_trinomial_modEq`), Theorems 4.10 & 4.11 (`not_inSameCyclotomicCoset_evenNihoExp`, `not_mem_cyclotomicCoset_evenNihoExp_inv`, `not_isCyclotomicEquivalent_evenNihoExp`), Theorems 4.12 & 4.13 (`not_inSameCyclotomicCoset_oddNihoExp`, `not_mem_cyclotomicCoset_oddNihoExp_inv`, `not_isCyclotomicEquivalent_oddNihoExp`), and $t = 2$ ($n = 5$), $t = 1$ ($n = 3$) witnesses. |
| `Papers/arxiv-2211.13485/Dobbertin.lean` | Direct Dobbertin coset inequivalence (`not_inSameCyclotomicCoset_dobbertinExp`), parity characterization of $\gcd(D_t, 2^{5t} - 1) = 1$ (`coprime_dobbertinExp_iff`), explicit odd-$t$ inverse `dobbertinInvRep` (`dobbertinExp_mul_dobbertinInvRep_modEq`) and fiber-drop coset non-membership (`not_mem_cyclotomicCoset_dobbertinExp_inv`), full Theorem 4.14 (`not_isCyclotomicEquivalent_dobbertinExp`), and $t = 1, 2$ ($n = 5, 10$) witnesses. |

See [Formalization Notes](#formalization-notes) for statement discrepancies identified in `arXiv:2211.13485v2` together with their compiling counterexamples and repaired statements.

## Formalization Notes

This document records mathematical statement discrepancies and minor typographical notes identified
in the compiled LaTeX source `main.tex` of Nikolay Kaleyski, Kjetil
Nesheim, and Pantelimon Stănică, *"An infinite family of 0-APN monomials with two parameters"*
(`arXiv:2211.13485v2`), under the paper's standing assumption that extension degrees and exponent
parameters are positive integers. Each substantive discrepancy pairs a compiling counterexample in
`namespace Papers.arxiv_2211_13485` with the repaired theorem proved under standard Lean axioms.

### 1. Boundary Case $l = 1$ in Corollary 3.4 (`main.tex:390-395`)

- **Compiled statement**: For natural numbers $n, l, k$, if $x^{e(l, k)} + (x + 1)^{e(l, k)} + 1$
  vanishes for some $x \in \mathbb{F}_{2^n}$, then $x \in \mathbb{F}_{2^{\gcd(jk, n)}}$ for some
  $j \in \{2, 3, \dots, l\}$; in particular, if $\gcd(jk, n) = 1$ for all
  $j \in \{2, 3, \dots, l\}$, then $x^{e(l, k)}$ is $0$-APN over $\mathbb{F}_{2^n}$.
- **Discrepancy**: When $l = 1$ (with $k \ge 1$ and $n \ge 2$), $e(1, k) = 1$, so
  $x^{e(1, k)} + (x + 1)^{e(1, k)} + 1 = x + (x + 1) + 1 = 0$ vanishes for every
  $x \in \mathbb{F}_{2^n}$ (including $x \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$), while the
  index set $\{2, \dots, 1\}$ is empty: no $j \in \{2, \dots, 1\}$ witnesses
  $x \in \mathbb{F}_{2^{\gcd(jk, n)}}$, the condition $\forall j \in \{2, \dots, 1\},\,
  \gcd(jk, n) = 1$ holds vacuously, and the linear map $x \mapsto x^1$ is $0$-APN over
  $\mathbb{F}_{2^n}$ ($n > 0$) if and only if $n = 1$ (`isZeroAPN_expFamily_one_iff`).
- **Counterexample & repair** (`Papers/arxiv-2211.13485/ZeroAPN.lean`):
  - Counterexample at $(n, l, k) = (2, 1, 1)$ over $\mathbb{F}_{2^2}$:
    `Papers.arxiv_2211_13485.corCascade_counterexample_l_eq_one`.
  - Repaired theorems with $2 \le l$:
    `Papers.arxiv_2211_13485.corCascade_mem_frobeniusPow`,
    `Papers.arxiv_2211_13485.isZeroAPN_of_forall_coprime`, and
    `Papers.arxiv_2211_13485.isZeroAPN_expFamily_iff_forall_gcd`.

### 2. Parameter $k$ Written for $n$ in Observation 4.2 (`main.tex:472-475`)

- **Compiled statement**: Observation 4.2 states that if $l < k$ and $\gcd(l, k) = 1$, then
  $\mathrm{wt}(e(l, k) \bmod (2^n - 1)) = l$. The immediately preceding sentence (`main.tex:470`)
  states the intended hypotheses $l < n$ and $\gcd(n, k) = 1$.
- **Discrepancy**: Under $l < k$ and $\gcd(l, k) = 1$, the modular reduction modulo $2^n - 1$ can
  wrap and collapse exponents when $\gcd(k, n) > 1$. For $(n, l, k) = (3, 2, 3)$, $l = 2 < 3 = k$,
  $l < n$, and $\gcd(2, 3) = 1$, yet $e(2, 3) = 1 + 8 = 9 \equiv 2 \pmod{2^3 - 1}$ has binary
  Hamming weight $1 \ne 2$.
- **Counterexample & repair** (`Papers/arxiv-2211.13485/ExponentWeights.lean`):
  - Counterexample at $(n, l, k) = (3, 2, 3)$:
    `Papers.arxiv_2211_13485.obsCoprime_counterexample`.
  - Repaired theorem under $l < n$ and $\gcd(k, n) = 1$:
    `Papers.arxiv_2211_13485.popcount_expFamily_mod_eq`.

### 3. Swapped Parameters in the Gold-Inverse Formula (`main.tex:250` and `main.tex:596`)

- **Compiled statement**: Both the introduction (`main.tex:250`) and Section 4.1 (`main.tex:596`)
  write the multiplicative inverse of the Gold exponent $2^r + 1$ over $\mathbb{F}_{2^n}$ ($n$ odd,
  $\gcd(n, r) = 1$) as $e(2r, \frac{n+1}{2}) = \sum_{i=0}^{\frac{n-1}{2}} 2^{2ir}$.
- **Discrepancy**: By Definition 3.1 ($e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$), the sum
  $\sum_{i=0}^{(n-1)/2} 2^{2ir}$ has $(n + 1)/2$ terms with step $2r$ and therefore equals
  $e(\frac{n+1}{2}, 2r)$ rather than $e(2r, \frac{n+1}{2})$. At $(n, r) = (5, 1)$, $n = 5$ is odd
  and $\gcd(5, 1) = 1$, yet $e(2, 3) = 9$ is not cyclotomic equivalent to $2^1 + 1 = 3$ modulo
  $2^5 - 1 = 31$, whereas $e(3, 2) = 21$ satisfies $3 \cdot 21 = 63 \equiv 1 \pmod{31}$.
- **Counterexample & repair** (`Papers/arxiv-2211.13485/ExponentWeights.lean`):
  - Counterexample at $(n, r) = (5, 1)$:
    `Papers.arxiv_2211_13485.not_isCyclotomicEquivalent_goldExp_swapped_witness`.
  - Repaired inverse and cyclotomic-equivalence theorems for $e((n + 1)/2, 2r)$:
    `Papers.arxiv_2211_13485.goldExp_mul_expFamily_eq_one` and
    `Papers.arxiv_2211_13485.isCyclotomicEquivalent_goldExp_inv`.

### 4. Statement Hypotheses and Parameter Order in Theorem 4.9 (`main.tex:832-835`)

- **Compiled statement**: Theorem 4.9 writes: *"The inverse of the Kasami exponent
  $K_t = 2^{2t} + 2^t - 1$ is cyclotomic equivalent to $e(l, i)$ over $\mathbb{F}_{2^n}$,
  $\gcd(n, t) = 1$, if and only if $t = 1$, or $t = n - 1$, and this happens for
  $(l, i) = e(2, \frac{n+1}{2})$ (hence $K_1^{-1}$ and $K_{n-1}^{-1}$ are in the same cyclotomic
  class)."*
- **Discrepancies relative to the proof (`main.tex:836-1229`) and `main.tex:1231-1232`**:
  1. The inline formula writes $2^{2t} + 2^t - 1$ instead of the Kasami exponent
     $K_t = 2^{2t} - 2^t + 1$ from Table 1 (`main.tex:299`), `main.tex:726`, and line 837 of the
     proof.
  2. The theorem statement omits that $n$ is odd, which is used explicitly in Case 1 of the proof
     (`main.tex:862`, *"due to $n$ being odd"*): when $n > 0$ is even and $\gcd(n, t) = 1$, $t$ is
     odd and $3 \mid \gcd(2^{2t} - 2^t + 1, 2^n - 1)$, so $K_t$ has no multiplicative inverse
     modulo $2^n - 1$.
  3. The theorem statement omits $n > 5$, although the proof derives $n \le 5$ in several branches
     (`main.tex:887, 904, 961, 1118, 1171, 1191`) and `main.tex:1231-1232` notes that Kasami
     exponents admit $e(l, k)$ representations at $n = 5$: for odd $n = 5$ and $t = 2 \notin
     \{1, 4\}$, $\gcd(5, 2) = 1$ and $K_2 = 13$ satisfies $13 \cdot e(2, 1) = 39 \equiv 2^3
     \pmod{31}$, so $e(2, 1)$ lies in the $2$-cyclotomic coset of $K_2^{-1}$ modulo $31$.
  4. The statement writes $(l, i) = e(2, \frac{n+1}{2})$, swapping the two parameters relative to
     lines 842 and 848 of the proof ($l = (n + 1)/2, i = 2$, i.e. $e(\frac{n+1}{2}, 2)$): at
     $(n, t) = (5, 1)$, $e(2, 3) = 9$ is not in the $2$-cyclotomic coset of $K_1^{-1} = 3^{-1}$
     modulo $31$, whereas $e(3, 2) = 21 \equiv 3^{-1} \pmod{31}$.
- **Counterexamples & repair** (`Papers/arxiv-2211.13485/KasamiInverse.lean`):
  - Counterexamples: `Papers.arxiv_2211_13485.three_dvd_gcd_kasamiExp_of_even`,
    `Papers.arxiv_2211_13485.not_coprime_kasamiExp_even_witness`,
    `Papers.arxiv_2211_13485.kasamiExp_inv_five_counterexample`, and
    `Papers.arxiv_2211_13485.kasamiExp_inv_swapped_pair_counterexample`.
  - Repaired theorems for odd $n \ge 3$ and odd $n > 5$:
    `Papers.arxiv_2211_13485.kasamiExp_one_inv_mem_cyclotomicCoset`,
    `Papers.arxiv_2211_13485.kasamiExp_sub_one_inv_mem_cyclotomicCoset`,
    `Papers.arxiv_2211_13485.cyclotomicCoset_kasamiExp_one_inv_eq`,
    `Papers.arxiv_2211_13485.not_mem_cyclotomicCoset_kasamiExp_inv`,
    `Papers.arxiv_2211_13485.exists_expFamily_mem_cyclotomicCoset_kasamiExp_inv_iff`, and
    `Papers.arxiv_2211_13485.not_isCyclotomicEquivalent_kasamiExp`.

### 5. Swapped Parameters in the $t = 1$ Dobbertin-Inverse Remark (`main.tex:1644`)

- **Compiled statement**: In the concluding discussion of Section 4.6 (`main.tex:1644`), for
  $t = 1$ ($n = 5$) and $D_1 = 29 \equiv -2 \pmod{2^5 - 1}$, the text writes
  $D_1^{-1} \equiv 15 \pmod{2^5 - 1} = e(1, 4)$.
- **Discrepancy**: By Definition 3.1, $e(1, 4) = 1 \not\equiv 15 \pmod{31}$, whereas
  $15 = 1 + 2 + 4 + 8 = e(4, 1)$.
- **Counterexample & repair** (`Papers/arxiv-2211.13485/Dobbertin.lean`):
  - Disproof of $D_1^{-1} \equiv e(1, 4) \pmod{31}$:
    `Papers.arxiv_2211_13485.dobbertinExp_one_inv_ne_swapped`.
  - Repaired identity $D_1^{-1} \equiv e(4, 1) \pmod{31}$:
    `Papers.arxiv_2211_13485.dobbertinExp_one_inv_eq`.

### 6. Minor Exposition & Notation Notes (`main.tex:728` and `main.tex:1493`)

- **Kasami $\gcd(i, n) = 2$ length reduction (`main.tex:728`)**: At `main.tex:728`, the prose notes
  that when $\gcd(i, n) = 2$ and $t < n/2$, Lemma 4.4 restricts the candidate
  length to $l = t + 1$, and Theorem 4.8 states only $\gcd(i, n) = 1$. At
  the boundary even dimension $n = 2t + 2$ ($n/2 = t + 1$), lengths $n/2 \le l \le n$ modulo
  $3n/2$ also have binary weight $n/2 = t + 1$; `not_inSameCyclotomicCoset_kasamiExp_all` in
  `WelchKasami.lean` rules out all $l, i \in \mathbb{N}$ with $\gcd(i, n) \le 2$ via adjacent
  even-odd bit-pair exclusion.
- **Odd-Niho inverse exponent notation (Theorem 4.13, `main.tex:1493`)**: Theorem 4.13
  writes *"the inverse of the odd-parameter Niho function $(2^t + 2^{(3t+1)/2} - 1)^{2^n - 1}$"*,
  a typographical exponent for $(2^t + 2^{(3t+1)/2} - 1)^{-1} \bmod (2^n - 1)$ (or $x^{d^{-1}}$
  with $d^{-1} \equiv d^{2^n - 2} \pmod{2^n - 1}$); `not_mem_cyclotomicCoset_oddNihoExp_inv` and
  `not_isCyclotomicEquivalent_oddNihoExp` in `Niho.lean` formalize the multiplicative inverse
  `((oddNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹)` directly.
