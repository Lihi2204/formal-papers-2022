# Formalization of *Gauss's proof of Descartes's rule of signs* (`arXiv:2205.04249v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gauss's proof of Descartes's rule of signs*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04249 (`arXiv:2205.04249v2`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, identity, worked example, lemma, theorem, and
corollary of `arXiv:2205.04249v2` (`main.tex`, Sections 1–3).

One statement discrepancy was identified in Theorem 2 (Budan–Fourier,
): the preprint states the identity on the open interval
$(a, b)$ without requiring $f(b) \neq 0$, which fails at $f(x) = x - 1$ on $(0, 1)$. Both sharp
repaired forms — half-open $(a, b]$ for all real polynomials and open $(a, b)$ under $f(b) \neq 0$ —
are proved together with a compiling counterexample and quantified disproof of the unguarded
open-interval statement; see [Formalization Notes](#formalization-notes).

## Architecture & Module Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2205_04249` and are built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ℝ[X]`, `SignType`,
`List.signVariations`, `Polynomial.roots`, `Polynomial.rootMultiplicity`, `iteratedDeriv`, and
`Polynomial.derivSignVariations`).

### Reusable library module

- `PaperLib/Algebra/Polynomial/BudanFourier.lean` (`namespace Polynomial`): defines the
  derivative-sequence sign-variation count `Polynomial.derivSignVariations` over any linearly
  ordered commutative ring and proves the Budan–Fourier theorem over any real closed field
  (`Polynomial.budanFourier_Ioc`, `Polynomial.budanFourier_Ioc_int`,
  `Polynomial.budanFourier_Ioo_of_eval_ne_zero`, `Polynomial.budanFourier_Ioo_int_of_eval_ne_zero`),
  its consequence Descartes's rule of signs (`Polynomial.descartes_rule_of_signs_of_isRealClosed`),
  and concrete cubic and open-interval sharpness witnesses.

### Paper modules (`Papers/arxiv_2205_04249/`)

- `Papers/arxiv_2205_04249.lean`: root export module.
- `Papers/arxiv_2205_04249/SignVariation.lean`: Section 1 — sign sequences, non-additivity example,
  addition formula (Lemma 1), sign-sequence parity and triple properties (Lemma 2), analytic and
  polynomial derivative sequences, Taylor-coefficient sign-variation identity, degree-9 worked
  example, and shift invariance $V_g^{(n)}(0) = V_f^{(n)}(a)$.
- `Papers/arxiv_2205_04249/ZeroCounting.lean`: Section 2 — multiplicity-weighted zero-counting
  functions $Z_f(a, b)$, $Z_f(a, b]$, $Z_f[a, b)$, $Z_f(0, \infty)$, $Z_f(-\infty, 0)$, and
  $Z_f(a, \infty)$, reflection and shift identities, interval subtraction, and factoring out
  $x^{\mu}$ at $0$.
- `Papers/arxiv_2205_04249/GaussLemmas.lean`: Section 3 — Gauss's inductive sign-change index
  sequence and sign-variation jump for $(x - \lambda) h(x)$ (Lemma 3), and its iterated version for
  $h(x) \prod_{i=1}^k (x - \lambda_i)$ (Lemma 4).
- `Papers/arxiv_2205_04249/GaussProof.lean`: Section 3 — real-and-conjugate-pair factorization of
  monic real polynomials over $\mathbb{C}$ and Gauss's proof of Descartes's rule of signs
  (Theorem 1), plus its extension dropping $f(0) \neq 0$.
- `Papers/arxiv_2205_04249/BudanFourier.lean`: Section 2 — the $V_f^{(n)}(0) = 1$ unique simple
  positive root corollary, Descartes shift-difference identity on $(a, b]$, sharp repaired forms of
  Theorem 2 (Budan–Fourier) on $(a, b]$ and on $(a, b)$ under $f(b) \neq 0$, compiling
  counterexample and quantified disproof of the unguarded open-interval form, derivation of
  Descartes's rule from Budan–Fourier, and non-degenerate quartic and quadratic witnesses.

## Source-to-Lean Correspondence (`arXiv:2205.04249v2`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2205_04249.*`) |
| :--- | :--- |
| Section 1, sign sequence & non-additivity example (lines 214–242) | `signSeq`, `signVariations_signSeq`, `example_nonadditivity` |
| Lemma 1 (`Descartes:lemma:additionFormula`, lines 244–282) | `additionFormula_of_ne_zero`, `additionFormula_of_prefix_or_suffix_zero`, `additionFormula_of_eq_zero` |
| Lemma 2 (`Descartes:lemma:Descartes-parity`, lines 285–313) | `descartes_parity_even`, `descartes_parity_odd`, `descartes_triple_signVariations` |
| Section 1, $D_f^{(n)}$, $V_f^{(n)}$, Taylor identity & degree-9 example (lines 316–366) | `realDerivSeq`, `realDerivSignVariations`, `realDerivSignVariations_poly_eval`, `taylor_coeff_eq_iteratedDeriv_div_factorial`, `sign_taylor_coeff_eq_sign_iteratedDeriv`, `derivSignVariations_eq_taylor_coeff_list`, `example_degree_nine` |
| Section 1, shift invariance (`Descartes-Vg`, lines 368–383) | `realDerivSignVariations_comp_add_const`, `poly_derivSignVariations_shift` |
| Section 2, zero-counting functions & identities (`Descartes-5`, `Descartes-6`, lines 390–454) | `zeroCountIoo`, `zeroCountIoc`, `zeroCountIco`, `zeroCountPos`, `zeroCountNeg`, `zeroCountGt`, `zeroCountNeg_eq_zeroCountPos_comp_neg_X`, `zeroCountIoc_eq_sub_zeroCountGt`, `zeroCountGt_eq_zeroCountPos_comp_add_C`, `zeroCountIoc_eq_sub_shifted`, `exists_X_pow_mul_eval_zero_ne_zero` |
| Theorem 1 (`Descartes:theorem:Descartes`, lines 456–462 & 679–762) | `monic_real_complex_factorization`, `theorem_descartes`, `theorem_descartes_nat`, `theorem_descartes_all` |
| Corollary ($V_f^{(n)}(0) = 1$, lines 465–476) | `corollary_zeroCountPos_eq_one`, `corollary_unique_simple_positive_root` |
| Section 2, shift-difference identity (lines 478–496) | `descartes_difference_identity` |
| Theorem 2 (`realrooted:theorem:Budan-Fourier`, lines 502–508) | `theorem_budan_fourier_Ioc`, `theorem_budan_fourier_Ioc_nat`, `theorem_budan_fourier_Ioo`, `theorem_budan_fourier_open_interval_counterexample`, `not_budan_fourier_open_interval_unguarded` (see [Formalization Notes](#formalization-notes)) |
| Section 2, Budan–Fourier implies Descartes (line 510) | `descartes_of_budan_fourier` |
| Lemma 3 (`realrooted:lemma:Descartes-Gauss`, lines 528–655) | `lemma_descartes_gauss` |
| Lemma 4 (`realrooted:lemma:Descartes-5`, lines 659–676) | `lemma_descartes_iterated` |

## Formalization Notes

This document records statement discrepancies encountered when formalizing Melvyn B. Nathanson,
*Gauss's proof of Descartes's rule of signs* (`arXiv:2205.04249v2`,
`main.tex`).

### 1. Theorem 2 (Budan–Fourier): right-endpoint convention

- **Source location**: `main.tex` (`arXiv:2205.04249v2`), Section 2,
  Theorem 2 (, lines 502–508).
- **Statement in `arXiv:2205.04249v2`**:
  > Let $f(x)$ be a polynomial of degree $n$ and let $a, b \in \mathbf{R}$ with $a < b$. There
  > exists a nonnegative even integer $\nu$ such that
  > $$Z_f(a, b) = V_f^{(n)}(a) - V_f^{(n)}(b) - \nu.$$
- **Discrepancy**: Theorem 2 is stated on the open interval $(a, b)$ without assuming $f(b) \neq 0$,
  whereas the standard Budan–Fourier identity counts roots in the half-open interval $(a, b]$ (as
  used in the immediately preceding discussion on lines 435–438 and 478–496, which notes
  $f(b) \neq 0$). When $f(b) = 0$, the multiplicity of $b$ is excluded from $Z_f(a, b)$ while the
  corresponding sign variations have already disappeared from $V_f^{(n)}(b)$, so
  $V_f^{(n)}(a) - V_f^{(n)}(b) - Z_f(a, b)$ need not be even.
- **Counterexample**: Take $f(x) = x - 1$ (degree $n = 1$) and $a = 0 < b = 1$. Then:
  - $Z_f(0, 1) = 0$ (its unique root $1$ lies at the right endpoint, outside $(0, 1)$),
  - $D_f^{(1)}(0) = (-1, 1)$, so $V_f^{(1)}(0) = 1$,
  - $D_f^{(1)}(1) = (0, 1)$, so $V_f^{(1)}(1) = 0$.
  Hence $V_f^{(1)}(0) - V_f^{(1)}(1) - Z_f(0, 1) = 1$, which is odd, so no nonnegative even integer
  $\nu$ satisfies $Z_f(0, 1) = V_f^{(1)}(0) - V_f^{(1)}(1) - \nu$.
  - Formalized and verified in Lean under standard Lean axioms as
    `Papers.arxiv_2205_04249.theorem_budan_fourier_open_interval_counterexample` and
    `Papers.arxiv_2205_04249.not_budan_fourier_open_interval_unguarded` (in
    `Papers/arxiv_2205_04249/BudanFourier.lean`) and
    `Polynomial.budanFourier_open_interval_sharpness_witness` (in
    `PaperLib/Algebra/Polynomial/BudanFourier.lean`).
- **Formalized sharp repairs**:
  1. **Half-open interval $(a, b]$ (unconditional for all $f$ and $a < b$)**:
     `Papers.arxiv_2205_04249.theorem_budan_fourier_Ioc` (and `theorem_budan_fourier_Ioc_nat`),
     backed by `Polynomial.budanFourier_Ioc` over any real closed field, establishing
     $$Z_f(a, b] = V_f^{(n)}(a) - V_f^{(n)}(b) - \nu$$
     for a nonnegative even integer $\nu$.
  2. **Open interval $(a, b)$ under the exact endpoint condition $f(b) \neq 0$**:
     `Papers.arxiv_2205_04249.theorem_budan_fourier_Ioo`, backed by
     `Polynomial.budanFourier_Ioo_int_of_eval_ne_zero`, establishing
     $$Z_f(a, b) = V_f^{(n)}(a) - V_f^{(n)}(b) - \nu$$
     for a nonnegative even integer $\nu$ whenever $f(b) \neq 0$.
