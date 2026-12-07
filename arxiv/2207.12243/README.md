# Formalization of *On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Munesh Kumari, Kalika Prasad, and Hrishikesh Mahato, *On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25). All declarations live inside `namespace Papers.arxiv_2207_12243`.

## Source & Attribution

- **Title**: *On $k$-Mersenne and $k$-Mersenne-Lucas Octonions*
- **Author(s)**: Munesh Kumari, Kalika Prasad, Hrishikesh Mahato
- **Source**: https://arxiv.org/abs/2207.12243 (`arXiv:2207.12243v1`, staged 2022-07-25)
- **Copyright**: Copyright © 2022 Munesh Kumari, Kalika Prasad, Hrishikesh Mahato (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Modeling

- **Real octonions**: Modeled directly on the Cayley–Dickson double of the real quaternions `TauCeti.DivisionOctonionReal` (`TauCeti.CayleyDickson ℍ[ℝ]`), using `TauCeti.DivisionOctonionReal.linearIsometryEquivTuple` for coordinates and Euclidean norm, and explicitly verifying the full `8 × 8` multiplication table (`Papers.arxiv_2207_12243.octBasis_mul`) against Table 1 of the paper.
- **Linear recurrences and domain hypotheses**:
  - The scalar sequences $M_{k,n}$ and $m_{k,n}$ are realized as `LinearRecurrence.lucasU (3 * k) 2` and `LinearRecurrence.lucasV (3 * k) 2`.
  - Binet-dependent theorems for general `k : ℝ` carry the exact standing discriminant hypothesis `8 < 9 * k ^ 2` (or `8 ≤ 9 * k ^ 2` when no division by $\sqrt{9k^2 - 8}$ occurs), ensuring real distinct characteristic roots $\lambda_1, \lambda_2 = \frac{3k \pm \sqrt{9k^2 - 8}}{2}$.
  - Cassini identities carry the natural-number index bound `1 ≤ n` (matching $r = 1$ in Catalan's identity $n \ge r$, so $n - 1 \ge 0$).
  - Analytic ordinary generating functions carry the exact geometric-series convergence conditions `|lambda1 k * x| < 1` and `|lambda2 k * x| < 1` (`|x| < 1 / 2` for $k = 1$), alongside formal coordinate power series identities in `ℝ⟦X⟧` valid for arbitrary `k : ℝ`.
  - Four minor statement discrepancies in the source LaTeX (and one leftover subscript `k` in Section 4 Theorem 4.6 under the section's $k = 1$ specialization) are repaired in the main theorems and documented with compiling counterexamples on `TauCeti.DivisionOctonionReal` in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [OctonionBasis.lean](Papers/arxiv_2207_12243/OctonionBasis.lean) | Section 1 (`(1.1)`–`(1.3)` & Table 1) | Basis `octBasis`, coordinates `octCoord`, conjugation, norm, Table 1 (`octMulTable`, `octBasis_mul`), and bilinear combination helpers on `TauCeti.DivisionOctonionReal` |
| [Basic.lean](Papers/arxiv_2207_12243/Basic.lean) | Section 1 (and line 190) | Scalar sequences `kMersenne`/`kMersenneLucas`, characteristic roots `lambda1`/`lambda2`, scalar Binet formulas, characteristic octonions `alpha`/`beta`, and `alpha_mul_beta_ne_beta_mul_alpha` |
| [KMersenneOctonions.lean](Papers/arxiv_2207_12243/KMersenneOctonions.lean) | Section 2 | `kMersenneOctonion`, recurrence, repaired conjugation, norm, Binet formula, Catalan, Cassini, d'Ocagne, Vajda, repaired OGF, EGF, and finite sum (`k ≠ 1`) |
| [KMersenneLucasOctonions.lean](Papers/arxiv_2207_12243/KMersenneLucasOctonions.lean) | Section 3 | `kMersenneLucasOctonion`, recurrence, repaired conjugation, norm, Binet formula, Catalan, Cassini, d'Ocagne, Vajda, OGF, EGF, and finite sum (`k ≠ 1`) |
| [MersenneOctonions.lean](Papers/arxiv_2207_12243/MersenneOctonions.lean) | Section 4 ($k = 1$) | `mersenneOctonion`, `mersenneLucasOctonion`, norms, Binet formulas, Catalan, repaired Cassini, d'Ocagne, Vajda, OGF, EGF, and finite sums |
| [Errata.lean](Papers/arxiv_2207_12243/Errata.lean) | Sections 2–4 errata & non-vacuity | Compiling counterexamples for the 4 source discrepancies on `TauCeti.DivisionOctonionReal` and joint intended-domain witness `joint_domain_nonvacuity_witness` |

## Theorem-to-Lean Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2207_12243`.

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Section 1, `(1.1)`–`(1.3)` & Table 1 | `octonion_eq_sum_octBasis`, `star_octonion_eq_sub_sum`, `norm_octonion_eq_sqrt_sum_sq`, `norm_eq_sqrt_re_mul_star`, `norm_eq_sqrt_star_mul`, `norm_eq_sqrt_octCoord_mul_star`, `norm_eq_sqrt_octCoord_star_mul`, `octBasis_mul` |
| Section 1, `(1.4)`–`(1.6)` & root laws | `kMersenne`, `kMersenneLucas`, `lambda1`, `lambda2`, `lambda1_add_lambda2`, `lambda1_mul_lambda2`, `lambda1_sub_lambda2`, `lambda1_div_lambda2`, `lambda2_div_lambda1`, `kMersenne_eq_binet`, `kMersenneLucas_eq_binet` |
| Section 2, Def. 2.1, `(2.2)`, conjugate | `kMersenneOctonion`, `kMersenneOctonion_add_two`, `star_kMersenneOctonion` |
| Section 2, Thms. 2.1–2.2 (Norm & Binet) | `norm_kMersenneOctonion`, `kMersenneOctonion_eq_binet` |
| Section 2, Thms. 2.3–2.6 (Catalan, Cassini, d'Ocagne, Vajda) | `kMersenneOctonion_catalan_left`, `kMersenneOctonion_catalan_right`, `kMersenneOctonion_cassini_left`, `kMersenneOctonion_cassini_right`, `kMersenneOctonion_dOcagne`, `kMersenneOctonion_vajda` |
| Section 2, Thms. 2.7–2.8 (OGF, EGF, Finite Sum) | `hasSum_kMersenneOctonion_ogf`, `tsum_kMersenneOctonion_ogf`, `powerSeries_kMersenne_ogf`, `hasSum_kMersenneOctonion_egf`, `tsum_kMersenneOctonion_egf`, `sum_kMersenneOctonion` |
| Section 3, Def. 3.1, `(3.2)`, conjugate | `kMersenneLucasOctonion`, `kMersenneLucasOctonion_add_two`, `star_kMersenneLucasOctonion` |
| Section 3, Thms. 3.1–3.2 (Norm & Binet) | `norm_kMersenneLucasOctonion`, `kMersenneLucasOctonion_eq_binet` |
| Section 3, Thms. 3.3–3.6 (Catalan, Cassini, d'Ocagne, Vajda) | `kMersenneLucasOctonion_catalan_left`, `kMersenneLucasOctonion_catalan_right`, `kMersenneLucasOctonion_cassini_left`, `kMersenneLucasOctonion_cassini_right`, `kMersenneLucasOctonion_dOcagne`, `kMersenneLucasOctonion_vajda` |
| Section 3, Thms. 3.7–3.8 (OGF, EGF, Finite Sum) | `hasSum_kMersenneLucasOctonion_ogf`, `tsum_kMersenneLucasOctonion_ogf`, `powerSeries_kMersenneLucas_ogf`, `hasSum_kMersenneLucasOctonion_egf`, `tsum_kMersenneLucasOctonion_egf`, `sum_kMersenneLucasOctonion` |
| Section 4, Thms. 4.1–4.2 ($k=1$ Norms & Binet) | `norm_mersenneOctonion`, `norm_mersenneLucasOctonion`, `mersenneOctonion_eq_binet`, `mersenneLucasOctonion_eq_binet` |
| Section 4, Thms. 4.3–4.6 ($k=1$ Catalan, Cassini, d'Ocagne, Vajda) | `mersenneOctonion_catalan_left`/`right`, `mersenneLucasOctonion_catalan_left`/`right`, `mersenneOctonion_cassini_left`/`right`, `mersenneLucasOctonion_cassini_left`/`right`, `mersenneOctonion_dOcagne`, `mersenneLucasOctonion_dOcagne`, `mersenneOctonion_vajda`, `mersenneLucasOctonion_vajda` |
| Section 4, Thms. 4.7–4.8 ($k=1$ OGF, EGF, Finite Sum) | `hasSum_mersenneOctonion_ogf`, `tsum_mersenneOctonion_ogf`, `hasSum_mersenneLucasOctonion_ogf`, `tsum_mersenneLucasOctonion_ogf`, `hasSum_mersenneOctonion_egf`, `tsum_mersenneOctonion_egf`, `hasSum_mersenneLucasOctonion_egf`, `tsum_mersenneLucasOctonion_egf`, `sum_mersenneOctonion`, `sum_mersenneLucasOctonion` |

## Formalization Notes

Source: Munesh Kumari, Kalika Prasad, Hrishikesh Mahato, *On $k$-Mersenne and $k$-Mersenne-Lucas Octonions*, `arXiv:2207.12243` (staged 2022-07-25), `main.tex`.

All counterexamples below use the real division octonion carrier `TauCeti.DivisionOctonionReal`, reside in `namespace Papers.arxiv_2207_12243`, and satisfy all standing assumptions of the paper.

### 1. Section 2 Conjugate Display (`main.tex`, line 154)

- **Printed statement**:
  $$\overline{M\mathbb{O}}_{k,n} = M_{k,0} - \sum_{r=1}^{7} M_{k,n+r} e_r.$$
- **Discrepancy**: By Equation `(1.2)` and Definition 2.1, the real ($e_0$) coordinate of $M\mathbb{O}_{k,n}$ is $M_{k,n}$, whereas $M_{k,0} = 0$ identically. For $k = 1$ and $n = 1$ (with $8 < 9k^2$), the scalar part of $\overline{M\mathbb{O}}_{1,1}$ is $M_{1,1} = 1 \neq 0 = M_{1,0}$.
- **Counterexample**: `Papers.arxiv_2207_12243.erratum_kMersenneOctonion_conjugate_one_one` in `Papers/arxiv-2207.12243/Errata.lean`.
- **Repaired statement**: `Papers.arxiv_2207_12243.star_kMersenneOctonion` in `Papers/arxiv-2207.12243/KMersenneOctonions.lean` uses `kMersenne k n` as the scalar coefficient.

### 2. Section 2 Ordinary Generating Function, Part (1) (`main.tex`, line 264)

- **Printed statement**:
  $$\sum_{n=0}^{\infty} M\mathbb{O}_{k,n} x^n = \frac{M\mathbb{O}_{k,0} + x(M\mathbb{O}_{k,1} - 3k M\mathbb{O}_{k,0})}{1 - 3x + 2x^2}.$$
- **Discrepancy**: The denominator omits the factor $k$ on the linear term (the proof in `main.tex`, lines 279–280, derives the correct denominator $1 - 3kx + 2x^2$, matching Theorem 3.7(1) on line 428). At $k = 2$ and $x = 1/10$ (where $8 < 9k^2$, $|\lambda_1(2) \cdot \frac{1}{10}| < 1$, $|\lambda_2(2) \cdot \frac{1}{10}| < 1$, and both $1 - 6x + 2x^2$ and $1 - 3x + 2x^2$ are nonzero), comparing the $e_0$-coordinates yields $\frac{5}{21} \neq \frac{5}{36}$.
- **Counterexample**: `Papers.arxiv_2207_12243.erratum_kMersenneOctonion_ogf_two` in `Papers/arxiv-2207.12243/Errata.lean`.
- **Repaired statement**: `Papers.arxiv_2207_12243.hasSum_kMersenneOctonion_ogf` and `Papers.arxiv_2207_12243.tsum_kMersenneOctonion_ogf` (as well as the formal coordinate identity `Papers.arxiv_2207_12243.powerSeries_kMersenne_ogf`) in `Papers/arxiv-2207.12243/KMersenneOctonions.lean` use `1 - 3 * k * x + 2 * x ^ 2`.

### 3. Section 3 Conjugate Display (`main.tex`, line 323)

- **Printed statement**:
  $$\overline{m\mathbb{O}}_{k,n} = m_{k,0} - \sum_{r=1}^{7} m_{k,n+r} e_r.$$
- **Discrepancy**: As in Section 2, the scalar ($e_0$) coordinate of $m\mathbb{O}_{k,n}$ is $m_{k,n}$, whereas $m_{k,0} = 2$ identically. For $k = 1$ and $n = 1$ (with $8 < 9k^2$), the scalar part of $\overline{m\mathbb{O}}_{1,1}$ is $m_{1,1} = 3 \neq 2 = m_{1,0}$.
- **Counterexample**: `Papers.arxiv_2207_12243.star_kMersenneLucasOctonion_one_one_ne` in `Papers/arxiv-2207.12243/KMersenneLucasOctonions.lean` and `Papers.arxiv_2207_12243.erratum_kMersenneLucasOctonion_conjugate_one_one` in `Papers/arxiv-2207.12243/Errata.lean`.
- **Repaired statement**: `Papers.arxiv_2207_12243.star_kMersenneLucasOctonion` in `Papers/arxiv-2207.12243/KMersenneLucasOctonions.lean` uses `kMersenneLucas k n` as the scalar coefficient.

### 4. Section 4 Cassini Identities for Mersenne-Lucas Octonions, Parts (3)–(4) (`main.tex`, lines 506–510)

- **Printed statement**:
  $$m\mathbb{O}_{n+1} m\mathbb{O}_{n-1} - m\mathbb{O}_{n}^2 = 2^n [2\alpha\beta - \beta\alpha], \qquad m\mathbb{O}_{n-1} m\mathbb{O}_{n+1} - m\mathbb{O}_{n}^2 = 2^n [2\beta\alpha - \alpha\beta].$$
- **Discrepancy**: Setting $r = 1$ in Theorem 4.3(3)–(4) (`main.tex`, lines 494–497) gives
  $$2^n \bigl[\alpha\beta(2 - 1) + \beta\alpha(2^{-1} - 1)\bigr] = 2^{n-1} [2\alpha\beta - \beta\alpha]$$
  (and symmetrically $2^{n-1}[2\beta\alpha - \alpha\beta]$), matching Section 3 Cassini's identity at $k = 1$ ($\lambda_1 = 2, \lambda_2 = 1$). Thus the printed prefactor $2^n$ differs from the true prefactor $2^{n-1}$ by a factor of $2$. At $n = 1$ ($k = 1$), the $e_0$-coordinate of the left-hand side is $-253$, whereas the printed right-hand side has $e_0$-coordinate $-506 \neq -253$.
- **Counterexamples**: `Papers.arxiv_2207_12243.erratum_mersenneLucasOctonion_cassini_left_one` and `Papers.arxiv_2207_12243.erratum_mersenneLucasOctonion_cassini_right_one` in `Papers/arxiv-2207.12243/Errata.lean`, plus `Papers.arxiv_2207_12243.mersenneLucasOctonion_cassini_left_one_ne` and `Papers.arxiv_2207_12243.mersenneLucasOctonion_cassini_right_one_ne` in `Papers/arxiv-2207.12243/MersenneOctonions.lean`.
- **Repaired statements**: `Papers.arxiv_2207_12243.mersenneLucasOctonion_cassini_left` and `Papers.arxiv_2207_12243.mersenneLucasOctonion_cassini_right` in `Papers/arxiv-2207.12243/MersenneOctonions.lean` use `(2 : ℝ) ^ (n - 1)` for `1 ≤ n`.

### Notation Note: Section 4 Theorem 4.6 (`main.tex`, lines 525–526)

- In Section 4 (which specializes all results to $k = 1$), Theorem 4.6 retains a leftover subscript `k,` on the left-hand sides ($M\mathbb{O}_{k,n+i} M\mathbb{O}_{k,n+j} - M\mathbb{O}_{k,n} M\mathbb{O}_{k,n+i+j}$ and $m\mathbb{O}_{k,n+i} m\mathbb{O}_{k,n+j} - m\mathbb{O}_{k,n} m\mathbb{O}_{k,n+i+j}$) while specializing the right-hand sides to $k = 1$ ($M_i$, $2^j$). Under Section 4's standing $k = 1$ specialization, the identities hold as `Papers.arxiv_2207_12243.mersenneOctonion_vajda` and `Papers.arxiv_2207_12243.mersenneLucasOctonion_vajda` in `Papers/arxiv-2207.12243/MersenneOctonions.lean`.
