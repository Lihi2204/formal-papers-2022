# Formalization of *Totally real points in the Mandelbrot set* (`arXiv:2211.15725v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Totally real points in the Mandelbrot set*
- **Author(s)**: Xavier Buff and Sarah Koch
- **Source**: https://arxiv.org/abs/2211.15725 (`arXiv:2211.15725v1`, 2022-11-28)
- **Copyright**: Copyright © 2022 Xavier Buff, Sarah Koch (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under the disclaimer of warranties and limitation of liability in Section 5 of CC BY 4.0 (provided "as-is" without warranties of any kind).
- **Modifications**: These Lean 4 modules (`Papers/arxiv_2211_15725.lean` and `Papers/arxiv_2211_15725/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert or imply that Xavier Buff, Sarah Koch, or any attribution party endorses this adaptation or its use.

## Formalization Notes

None. All definitions, propositions, background arithmetic characterizations, and remarks in `totallyreal.tex` (`arXiv:2211.15725v1`) are formalized without modification on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2211_15725`.

## Mathematical Summary

For $c \in \mathbb{C}$, let $f_c(z) := z^2 + c$ (`Complex.quadraticMap c`) and let
\[
  M := \bigl\{c \in \mathbb{C} \;\big|\; \forall n \ge 1,\; f_c^{\circ n}(0) \in \overline{D}(0, 2)\bigr\}
\]
denote the Mandelbrot set (`Complex.mandelbrotSet`). An algebraic number $c \in \overline{\mathbb{Q}}$ (`algebraicClosure ℚ ℂ`) is *totally real* (`Papers.arxiv_2211_15725.IsTotallyRealElem c`) if all of its complex Galois conjugates belong to $\overline{\mathbb{Q}} \cap \mathbb{R}$.

1. **Postcritically finite parameters (Proposition 1)**:
   Revisiting the theorem of Noytaptim and Petsche, every postcritically finite parameter $c \in \mathbb{C}$ (`Papers.arxiv_2211_15725.IsPostcriticallyFiniteQuadratic c`) is an algebraic integer whose Galois conjugates are also postcritically finite, and every real postcritically finite parameter lies in $[-2, 0]$ (since the critical orbit converges to an attracting fixed point on $(0, \frac{1}{4})$, converges to the parabolic fixed point $\frac{1}{2}$ at $c = \frac{1}{4}$, and diverges to $\infty$ on $(-\infty, -2) \cup (\frac{1}{4}, +\infty)$). Solving $a^2 - c a + 1 = 0$ and applying Kronecker's root-of-unity theorem yields $c \in \{-2, -1, 0\}$.
2. **Parabolic parameters (Proposition 2)**:
   Every parabolic parameter $c \in \mathbb{C}$ (`Papers.arxiv_2211_15725.IsParabolicQuadratic c`) satisfies $4 c \in \overline{\mathbb{Z}}$ with $4 c$ a unit in $\overline{\mathbb{Z}} / 2\overline{\mathbb{Z}}$ (Bousch and Milnor), and every Galois conjugate of $c$ is also parabolic. By Fatou's parabolic critical-orbit theorem, any real parabolic parameter outside $\{\frac{1}{4}, -\frac{3}{4}, -\frac{5}{4}\}$ lies in $[-2, -\frac{5}{4})$ (excluding $(-\frac{3}{4}, \frac{1}{4})$ via the main cardioid, $(-\frac{5}{4}, -\frac{3}{4})$ via the period-$2$ bulb, and $(-\infty, -2) \cup (\frac{1}{4}, +\infty)$ via exterior escape). Setting $b := 4 c + 6 \in [-2, 1)$ and solving $a^2 - b a + 1 = 0$ via Kronecker's theorem restricts $c$ to $\{-2, -\frac{7}{4}, -\frac{3}{2}, \frac{\sqrt{5} - 13}{8}, \frac{-\sqrt{5} - 13}{8}\}$. Eliminating $-2$, $-\frac{3}{2}$ ($4 c = -6$ is not a unit modulo $2$), $\frac{\sqrt{5} - 13}{8}$ (which admits an attracting cycle of period $4$), and $\frac{-\sqrt{5} - 13}{8}$ (Galois conjugate of $\frac{\sqrt{5} - 13}{8}$), while exhibiting explicit parabolic cycles of periods $1, 1, 2, 3$ at $\frac{1}{4}, -\frac{3}{4}, -\frac{5}{4}, -\frac{7}{4}$, establishes that the totally real parabolic parameters are precisely $\frac{1}{4}$, $-\frac{3}{4}$, $-\frac{5}{4}$, and $-\frac{7}{4}$.
3. **Dynatomic discriminant remark (Valentin Huguin)**:
   For every $n \ge 1$, $\mathrm{discr}_Z(f_c^{\circ n}(Z) - Z) = P_n(4 c)$ for $P_n \in \mathbb{Z}[X]$ (`Polynomial.quadraticDynatomicDiscr n`) with $\pm P_n$ monic and $P_n(0) = \mathrm{discr}_Z(Z^{2^n} - Z) \equiv 1 \pmod{2}$. Hence $P_n(-6) \equiv 1 \pmod{2}$, so all roots of $f_{-3/2}^{\circ n}(Z) - Z$ are simple and $c = -\frac{3}{2}$ is not parabolic. Closed-form factorizations of $P_1, P_2, P_3, P_4$ are also proved.

## Section-to-Module Mapping

| Source section in `totallyreal.tex` (`arXiv:2211.15725v1`) | Lean module(s) | Key declarations (in `Papers.arxiv_2211_15725`) |
| :--- | :--- | :--- |
| Introduction: Mandelbrot disk criterion, Definitions 1–3, arithmetic properties of PCF and parabolic parameters | `Papers.arxiv_2211_15725.Defs`, `Papers.arxiv_2211_15725.TotallyReal` | `IsPostcriticallyFiniteQuadratic`, `IsParabolicQuadratic`, `IsTotallyRealElem`, `isTotallyRealElem_tfae`, `mem_mandelbrotSet_iff_forall_one_le_mem_closedBall` |
| Section 1: *Postcritically finite parameters* and Proposition 1 | `Papers.arxiv_2211_15725.KroneckerJoukowski`, `Papers.arxiv_2211_15725.PostcriticallyFinite` | `isPostcriticallyFiniteQuadratic_mem_mandelbrotSet`, `eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Icc_neg_two_zero`, `isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet`, `mem_Icc_neg_two_zero_of_isPostcriticallyFiniteQuadratic_ofReal`, `isTotallyRealElem_and_isPostcriticallyFiniteQuadratic_iff` |
| Section 2: *Parabolic parameters* and Proposition 2 | `Papers.arxiv_2211_15725.KroneckerJoukowski`, `Papers.arxiv_2211_15725.Parabolic` | `isParabolicQuadratic_mem_mandelbrotSet`, `eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one`, `isParabolicQuadratic_isIntegral_four_mul`, `isParabolicQuadratic_isUnit_quotient_two`, `exists_isAttractingPeriodicPt_four_sqrtFiveMinusThirteenDivEight`, `isTotallyRealElem_and_isParabolicQuadratic_iff` |
| Section 2, Remark: Dynatomic discriminants $P_n$ and Huguin's mod-$2$ non-parabolicity proof for $c = -\frac{3}{2}$ | `Papers.arxiv_2211_15725.DynatomicDiscriminant` | `eval_neg_six_quadraticDynatomicDiscr_modEq_two`, `separable_polyIterate_quadraticPoly_neg_three_halves`, `not_isParabolicQuadratic_neg_three_halves_of_separable`, `isParabolicQuadratic_totallyReal_of_dynatomicDiscr`, `quadraticDynatomicDiscr_one`, `quadraticDynatomicDiscr_two`, `quadraticDynatomicDiscr_three`, `quadraticDynatomicDiscr_four` |
| Umbrella re-export | `Papers.arxiv_2211_15725` (`Papers/arxiv_2211_15725.lean`) | Re-exports `Defs`, `TotallyReal`, `KroneckerJoukowski`, `PostcriticallyFinite`, `Parabolic`, and `DynatomicDiscriminant` |
