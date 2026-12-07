# `arxiv-2211.16810` — *A note on additive complements of the squares*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, and Yutong Xia
**Source:** `main.tex` (`arXiv:2211.16810v3`, also published in *Discrete Mathematics*, 2026, `https://doi.org/10.1016/j.disc.2025.114763`)
**Umbrella module:** `Papers.arxiv_2211_16810` (`Papers/arxiv_2211_16810.lean`)

## Formalization Notes

None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *A note on additive complements of the squares*
- **Author(s)**: Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, Yutong Xia
- **Copyright**: Copyright © 2022 Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, Yutong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16810 (`arXiv:2211.16810v3`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Let $\mathcal{S} = \{1^2, 2^2, 3^2, \dots\} \subseteq \mathbb{N}$ (`Set.positiveSquares`) be the set
of positive integer squares and $\mathcal{W} = \{w_n\}_{n=1}^{\infty} \subseteq \mathbb{N}$ be an
asymptotic additive complement of $\mathcal{S}$ (`W.IsAdditiveComplement Set.positiveSquares`), with
representation function $R_{\mathcal{S},\mathcal{W}}(n) = \#\{(s, w) \in \mathcal{S} \times
\mathcal{W}: s + w = n\}$ (`Set.sumRepCount Set.positiveSquares W n`). This formalization proves under
standard Lean axioms:

1. **Square-root cumulative representation excess**: for all sufficiently large
   $N \in \mathbb{N}$,
   $$\sum_{n=1}^{N} R_{\mathcal{S},\mathcal{W}}(n) - N \ge 0.193 N^{1/2}$$
   (`Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge`,
   `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_ge_rpow`), established by partitioning
   $\mathcal{W}$ into residue classes modulo $4\lfloor \delta \sqrt{N} \rfloor$, proving the uniform
   difference-of-squares residue-class lemma (,
   `Papers.arxiv_2211_16810.eventually_sum_sumRepCount_sub_one_ge_realCount_sub_two`,
   `Papers.arxiv_2211_16810.eventually_sum_Icc_sumRepCount_sub_one_ge_realCount_sub_two`),
   combining with the Cilleruelo–Habsieger–Balasubramanian–Ramana $4 / \pi$ lower bound
   (, `Set.cilleruelo_liminf_natCount_div_sqrt_ge`), and evaluating at
   $(\delta, \delta_0) = (0.022, 0.084)$.
2. **Ben Green's problem**: for the strictly increasing
   $1$-indexed enumeration $\mathcal{W} = \{w_n\}_{n=1}^{\infty}$ (formalized via
   `Nat.nth (· ∈ W) (n - 1)`, shifted `Nat.nth (· ∈ W) n`, any `StrictMonoOn w (Set.Ici 1)` with
   `w '' Set.Ici 1` complementing $\mathcal{S}$, and any `StrictMono` sequence `w : ℕ+ → ℕ` with
   `Set.range w` complementing $\mathcal{S}$),
   $$\limsup_{n \to \infty} \frac{\frac{\pi^2}{16} n^2 - w_n}{n} \ge \frac{\pi}{4} + \frac{0.193 \pi^2}{8}$$
   (`Papers.arxiv_2211_16810.le_limsup_green_ratio_nth`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_succ`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_seq`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_pnat`), derived via the exact first-order
   Euler–Maclaurin quarter-circle summation identity (,
   `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_eq`), midpoint-reflection positivity of the
   fractional-part remainder integrals (,
   `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sub_sq_nonneg`), and the
   square-integer lattice upper bound (,
   `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_le`).

## Module Structure

- **Reusable `PaperLib` foundations (`PaperLib.Combinatorics.Additive`)**:
  - `PaperLib/Combinatorics/Additive/AdditiveComplement.lean`: `Set.natCount`, `Set.realCount`,
    `Set.IsAdditiveComplement`, `Set.sumRepCount`.
  - `PaperLib/Combinatorics/Additive/SquareComplement.lean`: `Set.positiveSquares`, order
    enumeration bridges (`Set.natCount_nth_of_infinite`, `Set.nth_sub_one_le_of_realCount_eq`),
    representation partial-sum identity (`Set.sum_Icc_sumRepCount_positiveSquares_eq_sum_natCount`),
    the unconditional Cilleruelo–Habsieger–Balasubramanian–Ramana $4 / \pi$ lower bound
    (`Set.cilleruelo_liminf_natCount_div_sqrt_ge`,
    `Set.eventually_natCount_ge_of_isAdditiveComplement_positiveSquares`,
    `Set.eventually_realCount_ge_of_isAdditiveComplement_positiveSquares`), and the sparse $O(\sqrt{N})$
    witness `Set.dyadicSquareComplement`.
- **Paper modules (`Papers/arxiv_2211_16810/`)**:
  - `RepresentationLowerBound.lean`: Section 2 residue-class excess lemma,
    parametric excess bound, Theorem 1.1, Chen–Fang growth corollaries, and residue-class / excess non-vacuity on `Set.dyadicSquareComplement`.
  - `QuarterCircleSum.lean`: Section 3 quarter-circle Euler–Maclaurin identity,
    midpoint-reflection remainder positivity, square-integer upper bound, and non-square counterexample at $N = 2$
    (`Papers.arxiv_2211_16810.not_sum_Icc_sqrt_sub_sq_le_two`).
  - `GreenProblem.lean`: Section 3 parametric `limsup` reduction, Theorem 1.2 in `Nat.nth`, `StrictMonoOn`, and `ℕ+` sequence forms, Ding's $\pi / 4$
    bound, numerical comparison across $1.0235$, Chen–Fang divergence to $+\infty$,
    and joint intended-domain non-vacuity
    (`Papers.arxiv_2211_16810.dyadicSquareComplement_joint_main_theorems`).
