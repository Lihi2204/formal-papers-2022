# A Short Note on the Pell-Lucas-Eisenstein Series (`arXiv:2207.06762v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory and the umbrella module `Papers/arxiv_2207_06762.lean` contain a complete,
unconditional Lean 4 formalization of *A Short Note on the Pell-Lucas-Eisenstein Series* by
Mine Uysal, Ilker Inam, and Engin Özkan (`arXiv:2207.06762v1`).

## Source & Attribution

- **Title**: *A Short Note on the Pell-Lucas-Eisenstein Series*
- **Author(s)**: Mine Uysal, Ilker Inam, and Engin Özkan
- **Copyright**: Copyright © 2022 Mine Uysal, Ilker Inam, and Engin Özkan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06762 (`arXiv:2207.06762v1`); DOI: https://doi.org/10.1142/S1793557122502199; Asian-European Journal of Mathematics Vol. 15, No. 5 (2022) 2250219
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical definition, theorem, and Section 2 half-series calculation of
`arXiv:2207.06762v1` (`main.tex`) is formalized in Lean 4 inside
`namespace Papers.arxiv_2207_06762` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero conditional open-conjecture
assumptions:

- **Arithmetic and algebraic theory of Pell–Lucas numbers (`PellLucas.lean`)**: recalls the
  canonical `PaperLib` Pell–Lucas carriers `Nat.pellLucas` ($Q_0 = 2$, $Q_1 = 2$,
  $Q_{n + 2} = 2 Q_{n + 1} + Q_n$) and `Int.pellLucas` on $\mathbb{Z}$
  (`Papers.arxiv_2207_06762.pellLucasNat` and `Papers.arxiv_2207_06762.pellLucas`), proves
  uniqueness under the two-sided recurrence, identifies both with the companion Lucas sequence
  $V_n(2, -1)$, recalls and generalizes the reflection identity $Q_{-n} = (-1)^n Q_n$ over
  $\mathbb{N}$, $\mathbb{Z}$, and arbitrary division rings, proves the real and complex Binet
  formulas $Q_n = (1 + \sqrt{2})^n + (1 - \sqrt{2})^n$, and establishes growth bounds
  $|Q_n| \ge 2$, $|n| \le |Q_n|$, and $|Q_{j - 1}| < 4 |Q_j|$.
- **Series, half-series, and analytic domain (`Series.lean`)**: defines the two-sided
  Pell–Lucas–Eisenstein series $Q_m(z) = \sum_{j \in \mathbb{Z}} (Q_j z + Q_{j - 1})^{-m}$ on
  $\mathbb{C}$ (`Papers.arxiv_2207_06762.pellLucasEisenstein`) and on the complex upper
  half-plane `UpperHalfPlane` (`Papers.arxiv_2207_06762.pellLucasEisensteinUpper`), the
  nonpositive and positive half-series `Papers.arxiv_2207_06762.pellLucasEisensteinNeg` and
  `Papers.arxiv_2207_06762.pellLucasEisensteinPos`, and the pole-and-accumulation-free domain
  `Papers.arxiv_2207_06762.pellLucasDomain`.
- **Weierstrass $\zeta(m)$ majorant, uniform convergence, and non-vanishing
  (`WeierstrassConvergence.lean`)**: proves domain membership for non-real points (in particular
  `UpperHalfPlane`), $z = 0$, and $z = 2$; establishes the explicit Weierstrass $\zeta(m)$ norm
  bound on non-real points ($\mathrm{Im}(z) \ne 0$) and `UpperHalfPlane` as well as uniform
  convergence on horizontal strips $\{z \in \mathbb{C} \mid \delta \le |\mathrm{Im}(z)|\}$ for
  integer weights $m > 1$; exhibits an upper-half-plane witness at
  $\tau = -1 + \frac{1}{100} i$ with $\|Q_2(\tau)\| > \|\zeta(2)\|$; and proves non-vanishing on
  `UpperHalfPlane` ($Q_2(4 i) \ne 0$).
- **Binet decomposition and sharp global convergence on $\mathbb{C}$ (`Convergence.lean`)**:
  proves Binet decompositions for $Q_j z + Q_{j - 1}$, establishes that every denominator at
  $z = 1 \pm \sqrt{2}$ is nonzero yet the series diverges there for every integer weight $m \ge 1$,
  proves the exact global convergence characterization on $\mathbb{C}$ (`Summable` holds for
  integer weight $m \ge 1$ if and only if $z \ne 1 - \sqrt{2}$ and $z \ne 1 + \sqrt{2}$), and
  derives the two-sided splitting $Q_m(z) = Q_m^-(z) + Q_m^+(z)$ on `pellLucasDomain`.
- **Half-series decompositions and even-weight functional equations (`FunctionalEquations.lean`)**:
  proves symmetry properties of `Papers.arxiv_2207_06762.pellLucasDomain`, termwise even-weight
  transformation identities, half-series shift and negation formulas for $Q_{2 k}^\pm(z + 2)$ and
  $Q_{2 k}^\pm(-z)$ (alongside counterexamples at $z = 4 i$, $k = 1$ refuting the unscaled
  boundary term), all four functional equations of $Q_{2 k}$ ($k \ge 1$) at $-1 / z$, $2 - z$,
  $z + 2$, and $-z$ on `pellLucasDomain` in both convergent `tsum` and `HasSum` forms, all four
  functional equations on `UpperHalfPlane`, and a joint non-vacuity witness at $z = 4 i$, $k = 1$.

Section 3 of `main.tex` (`main.tex:590–591`) consists solely of brief concluding remarks and
future-work prose with no formal definitions or theorems.

## Section-to-Module Mapping

| Paper section & item (`main.tex`, `arXiv:2207.06762v1`) | Lean module | Primary declarations (`Papers.arxiv_2207_06762.*`) |
| :--- | :--- | :--- |
| Section 1, Definition 1.1 (`main.tex:464–467`): Pell–Lucas sequence $Q_n$ | `Papers/arxiv_2207_06762/PellLucas.lean` | `pellLucasNat`, `pellLucas`, `pellLucasNat_eq_two_mul_sub_add_sub`, `pellLucas_eq_two_mul_sub_one_add_sub_two`, `eq_pellLucas_of_rec`, `cast_pellLucasNat_eq_lucasV`, `cast_pellLucas_eq_lucasVZ` |
| Section 1, Definition 1.2 (`main.tex:471–475`): Pell–Lucas–Eisenstein series $Q_m(z)$ | `Papers/arxiv_2207_06762/Series.lean` | `pellLucasDenom`, `pellLucasEisensteinTerm`, `pellLucasEisenstein`, `pellLucasEisensteinUpper`, `pellLucasDomain` |
| Section 1, Theorem 1.3 & Proof (`main.tex:478–483`): convergence, $\zeta(m)$ bound, and uniform convergence | `Papers/arxiv_2207_06762/WeierstrassConvergence.lean`, `Papers/arxiv_2207_06762/Convergence.lean` | `summable_pellLucasEisensteinTerm_of_im_ne_zero`, `tsum_norm_pellLucasEisensteinTerm_le_zeta`, `norm_pellLucasEisenstein_le_zeta`, `norm_pellLucasEisensteinUpper_le_zeta`, `tendstoUniformlyOn_pellLucasEisenstein_of_le_abs_im`, `summable_pellLucasEisensteinTerm_iff`, `summable_pellLucasEisensteinTerm_of_mem_pellLucasDomain` |
| Section 1, Theorem 1.4 (`main.tex:487–489`): reflection law $Q_{-n} = (-1)^n Q_n$ | `Papers/arxiv_2207_06762/PellLucas.lean` | `pellLucas_neg_natCast`, `pellLucas_neg`, `cast_pellLucas_neg` |
| Section 1, Theorem 1.5 (`main.tex:492–501`): even-weight functional equations (i)–(iv) | `Papers/arxiv_2207_06762/FunctionalEquations.lean` | `pellLucasEisenstein_neg_one_div`, `pellLucasEisenstein_two_sub`, `pellLucasEisenstein_add_two`, `pellLucasEisenstein_neg`, `hasSum_pellLucasEisenstein_neg_one_div`, `hasSum_pellLucasEisenstein_two_sub`, `hasSum_pellLucasEisenstein_add_two`, `hasSum_pellLucasEisenstein_neg`, `pellLucasEisensteinUpper_modular_S`, `pellLucasEisensteinUpper_two_sub`, `pellLucasEisensteinUpper_add_two`, `pellLucasEisensteinUpper_neg` |
| Section 2, Proof of Theorem 1.5(i)–(ii) (`main.tex:511–532`): termwise identities and index reflection | `Papers/arxiv_2207_06762/FunctionalEquations.lean` | `pellLucasEisensteinTerm_neg_one_div`, `pellLucasEisensteinTerm_two_sub` |
| Section 2, Proof of Theorem 1.5(iii)–(iv) (`main.tex:540–580`): half-series splitting $Q_m = Q_m^- + Q_m^+$, shift laws, and swap laws | `Papers/arxiv_2207_06762/Series.lean`, `Papers/arxiv_2207_06762/Convergence.lean`, `Papers/arxiv_2207_06762/FunctionalEquations.lean` | `pellLucasEisensteinNeg`, `pellLucasEisensteinPos`, `pellLucasEisenstein_eq_neg_add_pos`, `pellLucasEisensteinPos_add_two`, `pellLucasEisensteinNeg_add_two`, `pellLucasEisensteinNeg_neg`, `pellLucasEisensteinPos_neg` |
| Umbrella re-export of the full paper formalization | `Papers/arxiv_2207_06762.lean` | Re-exports `PellLucas`, `Series`, `WeierstrassConvergence`, `Convergence`, and `FunctionalEquations` |

## Formalization Notes

Three minor statement discrepancies in `arXiv:2207.06762v1` (`main.tex`) are accompanied by compiled Lean 4 counterexample witnesses and sharp repaired statements under standard Lean axioms:

1. **Index bound $n \ge 3$ vs. $n \ge 2$ in Definition 1.1 (`main.tex:464–467`, `arXiv:2207.06762v1`)**:
   Definition 1.1 states $Q_0 = 2$, $Q_1 = 2$, and $Q_n = 2 Q_{n - 1} + Q_{n - 2}$ for $n \ge 3$,
   which leaves $Q_2$ unconstrained, whereas the paper's Section 2 series expansion
   (`main.tex:519`) evaluates $Q_2 = 6 = 2 Q_1 + Q_0$, $Q_3 = 14$, $Q_4 = 34$, and $Q_{-1} = -2$,
   $Q_{-2} = 6$, $Q_{-3} = -14$, $Q_{-4} = 34$ using the recurrence for all $n \ge 2$ and all
   $n \in \mathbb{Z}$.
   - *Counterexample witness*: `Papers.arxiv_2207_06762.exists_seq_rec_ge_three_ne_pellLucas`
     (`Papers/arxiv_2207_06762/PellLucas.lean`).
   - *Repaired formulation*: `Papers.arxiv_2207_06762.pellLucasNat` and
     `Papers.arxiv_2207_06762.pellLucas` alias `Nat.pellLucas` and `Int.pellLucas`, with
     `pellLucasNat_eq_two_mul_sub_add_sub` ($n \ge 2$),
     `pellLucas_eq_two_mul_sub_one_add_sub_two` ($n \in \mathbb{Z}$), and `eq_pellLucas_of_rec`.

2. **Pole-accumulation points $z = 1 \pm \sqrt{2}$ and Weierstrass $\zeta(m)$ prefactor in Theorem 1.3 (`main.tex:478–483`, `arXiv:2207.06762v1`)**:
   Theorem 1.3 asserts convergence of $Q_m(z)$ ($m > 1$) "on its domain" by bounding $Q_m(z)$ with
   $\zeta(m)$. First, the quadratic irrational points $z = 1 \pm \sqrt{2}$ satisfy
   $Q_j z + Q_{j - 1} \ne 0$ for all $j \in \mathbb{Z}$, yet are accumulation points of the poles
   $-Q_{j - 1} / Q_j$ where the series diverges for every integer weight $m \ge 1$. Second, on
   $\mathrm{Im}(z) \ne 0$ (in particular $\mathbb{H}$), the Weierstrass $\zeta(m)$ majorant
   requires a $z$-dependent prefactor
   $\|(2 z - 2)^{-m}\| + 2 |\mathrm{Im}(z)|^{-m} \mathrm{Re}(\zeta(m))$; without it,
   $\|Q_2(\tau)\| \le \|\zeta(2)\|$ fails on $\mathbb{H}$ (for instance at
   $\tau = -1 + \frac{1}{100} i$).
   - *Counterexample witnesses*: `Papers.arxiv_2207_06762.pellLucasDenom_ne_zero_one_sub_sqrt_two`,
     `Papers.arxiv_2207_06762.not_summable_pellLucasEisensteinTerm_one_sub_sqrt_two`,
     `Papers.arxiv_2207_06762.pellLucasDenom_ne_zero_one_add_sqrt_two`,
     `Papers.arxiv_2207_06762.not_summable_pellLucasEisensteinTerm_one_add_sqrt_two`
     (`Papers/arxiv_2207_06762/Convergence.lean`), and
     `Papers.arxiv_2207_06762.exists_upperHalfPlane_norm_pellLucasEisenstein_gt_zeta`
     (`Papers/arxiv_2207_06762/WeierstrassConvergence.lean`).
   - *Repaired formulation*: explicit $\zeta(m)$ majorant and uniform convergence on horizontal
     strips in `WeierstrassConvergence.lean` (`tsum_norm_pellLucasEisensteinTerm_le_zeta`,
     `norm_pellLucasEisenstein_le_zeta`, `norm_pellLucasEisensteinUpper_le_zeta`,
     `tendstoUniformlyOn_pellLucasEisenstein_of_le_abs_im`) and exact convergence on
     `pellLucasDomain` in `Convergence.lean` (`summable_pellLucasEisensteinTerm_iff`,
     `summable_pellLucasEisensteinTerm_of_mem_pellLucasDomain`).

3. **Scaling factor $z^{-2 k}$ on the $n = 1$ boundary term in Section 2 half-series shift equations (`main.tex:555, 557`, `arXiv:2207.06762v1`)**:
   In the proof of Theorem 1.5(iii), lines 555 and 557 write
   $Q_{2 k}^\pm(z + 2) = z^{-2 k} Q_{2 k}^\pm(1 / z) \mp (2 / z + 2)^{-2 k}$. Multiplying the
   $m = 1$ boundary term $(Q_1(1 / z) + Q_0)^{-2 k} = (2 / z + 2)^{-2 k}$ by $z^{-2 k}$ yields
   $z^{-2 k}(2 / z + 2)^{-2 k} = (2 z + 2)^{-2 k}$. The opposite-signed boundary terms still cancel
   upon addition, so Theorem 1.5(iii) ($Q_{2 k}(z + 2) = z^{-2 k} Q_{2 k}(1 / z)$) holds as stated.
   - *Counterexample witnesses*:
     `Papers.arxiv_2207_06762.pellLucasEisensteinPos_add_two_unscaled_ne` and
     `Papers.arxiv_2207_06762.pellLucasEisensteinNeg_add_two_unscaled_ne`
     (`Papers/arxiv_2207_06762/FunctionalEquations.lean`), evaluated at $z = 4 i \in \mathbb{H}$,
     $k = 1$.
   - *Repaired formulation*: `Papers.arxiv_2207_06762.pellLucasEisensteinPos_add_two` and
     `Papers.arxiv_2207_06762.pellLucasEisensteinNeg_add_two` with boundary term
     $\mp (2 z + 2)^{-2 k}$, yielding `pellLucasEisenstein_add_two` and
     `hasSum_pellLucasEisenstein_add_two`.
