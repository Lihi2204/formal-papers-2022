# Statistics on Bargraphs of Inversion Sequences of Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Iterated Kernel Argument in Theorem 3.4 (Section 3, lines 463–469)

- **Compiled source location (`arXiv:2203.07532v1`)**: `main.tex`, Section 3, Theorem 3.4 (lines 463–469).
- **Note**: In line 461, the kernel substitution $v = \rho(x) = \frac{1 - (p - q)x}{1 - (p - r)x}$ yields the functional equation
  $$B(x, 1) = \frac{\rho(x) - 1}{q} + \frac{r \rho(x)}{q} B(x \rho(x), 1).$$
  Iterating this identity $N$ times replaces $x$ successively by $w_0(x) = x$ and $w_j(x) = w_{j-1}(x) \rho(w_{j-1}(x)) = x v_0(x) v_1(x) \cdots v_{j-1}(x)$, so that the $j$-th factor in Theorem 3.4 is
  $$v_j(x) = \rho\bigl(x v_0(x) v_1(x) \cdots v_{j-1}(x)\bigr) \qquad (j \ge 1), \quad v_0(x) = \rho(x).$$
  Line 468 omits the prefix product $v_0(x) \cdots v_{j-2}(x)$ inside the argument of $\rho$ and writes $v_j(x) = \rho(x v_{j-1}(x))$ for $j \ge 1$.
- **Counterexample (`Papers/arxiv-2203.07532/LdaKernelOgf.lean`)**: For $p = 0$, $q = 1$, and $r = \frac{1}{2}$ (which satisfy $q \ne 0$ and $|r| < |q|$), $\rho(t) = \frac{1 + t}{1 + \frac{1}{2} t} = 1 + \frac{1}{2} t - \frac{1}{4} t^2 + O(t^3)$, so $v_0(x) = 1 + \frac{1}{2} x - \frac{1}{4} x^2 + O(x^3)$ and $v_1(x) = 1 + \frac{1}{2} x + O(x^3)$. At $j = 2$, the iterated product argument $x v_0(x) v_1(x) = x + x^2 + O(x^3)$ gives $[x^2] v_2(x) = \frac{1}{4}$, whereas the single-factor argument $x v_1(x) = x + \frac{1}{2} x^2 + O(x^3)$ gives $[x^2] \rho(x v_1(x)) = 0$ (and yields $[x^2] B(x, 1) = \frac{1}{4}$ instead of $b_2(1; 0, 1, \frac{1}{2}) = \frac{1}{2}$). Formalized in `Papers.arxiv_2203_07532.kernelIterSeries_line468_counterexample`:
  ```lean
  theorem kernelIterSeries_line468_counterexample :
      PowerSeries.coeff 2 (kernelIterSeries ℚ 0 1 (1 / 2) 2) = 1 / 4 ∧
        PowerSeries.coeff 2
          (kernelRhoSeries ℚ 0 1 (1 / 2) (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1)) = 0 ∧
        ldaPoly ℚ 2 1 0 1 (1 / 2) = 1 / 2
  ```
- **Amended statement (`Papers/arxiv-2203.07532/LdaKernelOgf.lean`)**: Defining $w_0(x) = x$, $w_{j+1}(x) = w_j(x)\rho(w_j(x))$ (`kernelIterArg`), and $v_j(x) = \rho(w_j(x))$ (`kernelIterSeries`), the $N$-step iteration `ldaOgfSeries_one_iter_eq` holds identically in $K\llbracket X \rrbracket$ for every field $K$ and $q \ne 0$, and the series $\sum_{j \ge 0} \frac{r^j (v_j(x) - 1)}{q^{j+1}} v_0(x) \cdots v_{j-1}(x)$ converges coefficient-wise to $B(x, 1)$ over $\mathbb{R}$ whenever $|r| < |q|$ (`hasSum_coeff_ldaOgfSeries_one`).

## Source & Attribution

- **Title**: *Statistics on bargraphs of inversion sequences of permutations*
- **Author(s)**: Toufik Mansour, Mark Shattuck
- **Copyright**: Copyright © 2022 Toufik Mansour, Mark Shattuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07532 (`arXiv:2203.07532v1`); Discrete Math. Letters 4 (2020), 37-44
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, bijections, recurrences, generating-function functional equations, closed-form formulas, and remarks of `arXiv:2203.07532v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Figure 1)**: 1-based inversion sequences `Combinatorics.InversionSequence n`, prefix-last decomposition `snocEquiv`, the inversion-table bijection `inversionTableEquiv : Equiv.Perm (Fin n) ≃ InversionSequence n`, and explicit verification of Figure 1 (`π = 524613 ↦ 121353`, area `15`, semi-perimeter `12`).
- **Section 2 (Area and Perimeter Statistics)**:
  - **Lemma 2.1 & Eq. (2)**: refined distribution $a_{n,i}(p,q)$ (`areaSperRefinedPoly_succ`) and polynomial recurrence for $a_n(y;p,q)$ (`areaSperPoly_succ_eq`).
  - **Theorem 2.1**: linear first-order functional differential equation for $f(x,y;p,q)$ (`hasDerivAt_areaSperEgf_eq`) and specialization $f(x,y;1,1) = \frac{y}{1-y}\ln\frac{1-xy}{1-x}$ (`areaSperEgf_one_one`).
  - **Corollary 2.1**: total bargraph area $\frac{n!}{2}\left(\binom{n+2}{2}-1\right)$ (`totalBargraphArea_eq`) and refined generating function $Pf(x,y)$ (`areaTotalEgf_eq`).
  - **Corollary 2.2**: total bargraph semi-perimeter $\frac{1}{12}(n^2+15n+8)n!$ (`totalBargraphSemiPerimeter_eq`) and differential equation for $Qf(x,y)$ (`hasDerivAt_sperTotalEgf_eq`).
  - **Proposition 2.1**: bijective sign-changing involutions proving $a_n(y;-1,1) = 0$ (`areaSperPoly_neg_one_one`) and $a_n(y;1,-1) = 2^{n-2}y^{n-1}(y-1)$ (`areaSperPoly_one_neg_one`).
  - **Proposition 2.2**: three-term recurrence for $a_{n,i}(p,q)$ (`areaSperRefinedPoly_three_term`, `areaSperRefinedPoly_succ_one`, `areaSperRefinedPoly_succ_two`).
  - **Theorem 2.2**: ordinary generating function functional equation (`areaSperOgf_func_eq`) and convergent $q$-series expansions (`areaSperOgf_one_one_eq`, `areaSperOgf_q_one_eq`).
- **Section 3 (Levels, Descents, and Ascents)**:
  - **Lemma 3.1**: refined joint distribution $b_{n,i}(p,q,r)$ (`ldaRefinedPoly_succ`) and polynomial recurrence for $b_n(y;p,q,r)$ (`one_sub_mul_ldaPoly_succ`).
  - **Corollary 3.1**: total levels $n!(H_n - 1)$, descents $\frac{1}{2}(n+1)! - n!H_n$, and ascents $\frac{n-1}{2}n!$ on $I_n$ (`totalLevelCount_eq`, `totalDescentCount_eq`, `totalAscentCount_eq`).
  - **Theorem 3.1**: linear first-order functional differential equation for $g(x,y;p,q,r)$ (`hasDerivAt_ldaEgf`).
  - **Theorem 3.2**: closed-form exponential generating functions for total levels, descents, and ascents on $I_{n,j}$ (`levelTotalEgf_eq`, `descentTotalEgf_eq`, `ascentTotalEgf_eq`) and boundary limit at $y \to 1$ (`tendsto_levelTotalEgf_one`).
  - **Theorem 3.3**: explicit bijections `levelsToCyclePermEquiv` (levels to permutation cycles, `Nat.stirlingFirst`) and `ascentsToAscentsPermEquiv` (ascents to permutation ascents, `Nat.eulerianNumber`).
  - **Remark 3.1**: first-letter correspondence with maximal tail inversion subsequences (`isGreatest_tailInversionSubseq_length`, `ascentsToAscentsPermEquiv_firstEntry_eq_iff`).
  - **Proposition 3.1**: sign-changing involution on non-binary inversion sequences proving $b_n(y;-t,t,t) = (-1)^n 2^{n-2} t^{n-1} (y-1)y$ (`ldaPoly_sign_balance`).
  - **Proposition 3.2**: three-term recurrence for $b_{n,i}(p,q,r)$ (`ldaRefinedPoly_three_term`, `ldaRefinedPoly_succ_one`).
  - **Theorem 3.4**: shifted polynomial recurrence (`ldaShiftedPoly_succ_eq`), bivariate OGF functional equation (`ldaOgfSeries_functional_eq`), and kernel-method product-series expansion (`hasSum_coeff_ldaOgfSeries_one`; see `## Formalization Notes` for the iterated kernel argument clarification in line 468).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Fig. 1 | `Papers/arxiv-2203.07532/PermInversion.lean` | `entry`, `snocEquiv`, `inversionTableEquiv`, `fig1Perm`, `inversionTable_fig1Perm_entry` |
| Section 1 & 3 (word stats) | `Papers/arxiv-2203.07532/WordStatistics.lean` | `levelCount`, `descentCount`, `ascentCount`, `revComplement`, `sum_orbitCount_perm_eq_factorial_mul_harmonic` |
| Section 2 (Lem. 2.1, Prop. 2.2) | `Papers/arxiv-2203.07532/BargraphAreaPerimeter.lean` | `bargraphArea`, `bargraphSemiPerimeter`, `areaSperRefinedPoly_succ`, `areaSperPoly_succ_eq`, `areaSperRefinedPoly_three_term` |
| Section 2 (Prop. 2.1) | `Papers/arxiv-2203.07532/BargraphSignBalance.lean` | `flipSecondEntry`, `areaSperPoly_neg_one_one`, `flipPreNonStaircase`, `areaSperPoly_one_neg_one` |
| Section 2 (Thm. 2.1, Cor. 2.1) | `Papers/arxiv-2203.07532/AreaPerimeterEgf.lean` | `areaSperEgf`, `hasDerivAt_areaSperEgf_eq`, `areaSperEgf_one_one`, `totalBargraphArea_eq`, `areaTotalEgf_eq` |
| Section 2 (Cor. 2.2, Thm. 2.2) | `Papers/arxiv-2203.07532/AreaPerimeterOgf.lean` | `totalBargraphSemiPerimeter_eq`, `hasDerivAt_sperTotalEgf_eq`, `areaSperOgf_func_eq`, `areaSperOgf_one_one_eq`, `areaSperOgf_q_one_eq` |
| Section 3 (Lem. 3.1, Cor. 3.1, Prop. 3.1–3.2) | `Papers/arxiv-2203.07532/LevelDescentAscent.lean` | `ldaRefinedPoly_succ`, `one_sub_mul_ldaPoly_succ`, `totalLevelCount_eq`, `totalDescentCount_eq`, `totalAscentCount_eq`, `ldaPoly_sign_balance`, `ldaRefinedPoly_three_term` |
| Section 3 (Thm. 3.3) | `Papers/arxiv-2203.07532/StirlingEulerianBijections.lean` | `levelsToCyclePermEquiv`, `sum_pow_levelCount_eq_sum_stirlingFirst`, `ascentsToAscentsPermEquiv`, `sum_pow_ascentCount_eq_sum_eulerian` |
| Section 3 (Thm. 3.1, Rem. 3.1) | `Papers/arxiv-2203.07532/LdaEgf.lean` | `ldaEgf`, `hasDerivAt_ldaEgf`, `levelTotalPoly_eq`, `ascentTotalPoly_eq`, `isGreatest_tailInversionSubseq_length` |
| Section 3 (Thm. 3.2) | `Papers/arxiv-2203.07532/LdaTotalsEgf.lean` | `levelTotalEgf_eq`, `descentTotalEgf_eq`, `ascentTotalEgf_eq`, `hasDerivAt_levelTotalEgf`, `tendsto_levelTotalEgf_one` |
| Section 3 (Thm. 3.4) | `Papers/arxiv-2203.07532/LdaKernelOgf.lean` | `ldaShiftedPoly_succ_eq`, `ldaOgfSeries_functional_eq`, `ldaOgfSeries_one_kernel_eq`, `hasSum_coeff_ldaOgfSeries_one` |
