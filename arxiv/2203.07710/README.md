# Formalization of *The number of nonunimodular roots of a reciprocal polynomial*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Dragan Stankov, *The number of nonunimodular roots of a reciprocal polynomial*,
`arXiv:2203.07710` (`LimitRatio.tex`).

### 1. Degenerate boundary case in eq. (15) (`LimitRatio.tex:546-556`, label `eq:Cint`)

### Statement in the paper

In Section 3 (`LimitRatio.tex:546-556`), the paper defines the indicator function
$$f_0(t) = \begin{cases} 1, & |f_2(t)| \ge |E(t)|, \\ 0, & \text{otherwise}, \end{cases}$$
and states eq. (15) (`eq:Cint`):
$$\lim_{n \to \infty} C(P_{2n+2l}) = \frac{1}{2\pi} \int_0^{2\pi} f_0(t)\,dt,$$
and correspondingly eq. (16) (`eq:Cint1`, `LimitRatio.tex:567-570`) with $f_0(2\pi u)$.

### Note

When $|E(t)| = |f_2(t)|$ holds identically for all $t \in \mathbb{R}$, the paper's non-strict
inequality $|f_2(t)| \ge |E(t)|$ makes $f_0(t) = 1$ everywhere, giving
$\frac{1}{2\pi} \int_0^{2\pi} f_0(t)\,dt = 1$. However, in this degenerate case the polynomial
$P_{2n+2l}(x)$ factors into a fixed peripheral polynomial times $(x^{n + m_0} \pm 1)^2$ for all
sufficiently large $n$, so all but at most $l$ of its $2n + 2l$ roots lie on the unit circle and
$\lim_{n \to \infty} C(P_{2n+2l}) = 0$.

A concrete counterexample satisfying all standing assumptions ($k = 1 > 0$, $l = 2$, monic
symmetric $b = (1, 0, 1)$, integer $a = (0, 2)$) has $P_{2n+4}(x) = (x^2 + 1)(x^{n+1} + 1)^2$,
$E(t) = 2 \cos t$, and $f_2(t) = -2 \cos t$, giving $LC(P_{2n+4}) = 0$ while
$\frac{1}{2\pi} \int_0^{2\pi} f_0(t)\,dt = 1$.

### Formalization and repair

- **Counterexample**: `Papers.arxiv_2203_07710.counterexample_eq_Cint_degenerate` proves (under
  standard Lean axioms) that for $k = 1$, $l = 2$, $a = (0, 2)$, $b = (1, 0, 1)$, we have
  $b_2 = 1$, $b_j = b_{2-j}$ for all $j \le 2$, `limitRatio 1 2 a b = 0`, and
  `(2 * Real.pi)⁻¹ * ∫ t in 0..(2 * Real.pi), limitIndicator 1 2 a b t = 1`.
- **Unconditional repair (strict indicator)**: Replacing $\ge$ by strict $>$ (`limitIndicatorStrict`,
  i.e. $|f_2(t)| > |E(t)|$) makes eqs. (15) and (16) hold unconditionally for all symmetric
  sequences with $b_l \ne 0$, proved in `Papers.arxiv_2203_07710.limitRatio_eq_limitRatioIntegral`
  and `Papers.arxiv_2203_07710.limitRatio_eq_unit_integral`.
- **Non-degenerate repair (original indicator $f_0$)**: Adding the non-degeneracy hypothesis
  $\exists t \in \mathbb{R},\ |E(t)| \ne |f_2(t)|$ restores the original eqs. (15) and (16) with
  $f_0$ verbatim (since the crossing set is finite and hence has measure zero), proved in
  `Papers.arxiv_2203_07710.limitRatio_eq_integral_nondegenerate`,
  `Papers.arxiv_2203_07710.limitRatio_eq_unit_integral_nondegenerate`, and
  `Papers.arxiv_2203_07710.tendsto_riemannSum_limitIndicator`.

## Source & Attribution

- **Title**: *The number of nonunimodular roots of a reciprocal polynomial*
- **Author(s)**: Dragan Stankov
- **Copyright**: Copyright © 2022 Dragan Stankov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07710 (`arXiv:2203.07710v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of all mathematical definitions, lemmas, theorems,
corollaries, and analytical identities in Dragan Stankov's paper *The number of nonunimodular
roots of a reciprocal polynomial* (`arXiv:2203.07710`, source file `LimitRatio.tex`). All results
are formalized inside `namespace Papers.arxiv_2203_07710` and proved under standard Lean axioms
only (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2203_07710.lean` | Public umbrella exporting all submodules |
| `Papers/arxiv_2203_07710/Defs.lean` | Root counts $I(P)$, $U(P)$, $E(P)$, ratio $C(P)$, reciprocal family $P_{2n+2l}$, envelope $E(t)$, central cosine sum $f_2(t)$, limit ratio $LC$, Boyd--Mossinghoff polynomials $P_{A,B}(x,y)$, Example 3 identity, and the paper's two open conjectures |
| `Papers/arxiv_2203_07710/LimitTheorem.lean` | Theorem 1.1 (Erdős--Turán discrepancy), Theorem 2.1 (existence and integral formula for $LC(P_{2n+2l})$), Section 3 integral formulas (eqs. (15)--(16)) and Riemann-sum convergence, and the degenerate-case counterexample to eq. (15) |
| `Papers/arxiv_2203_07710/SalemLimitZero.lean` | Quartic Salem polynomial $S_1$, power-root polynomials $S_m$ (eqs. (9)--(10)), Example 2 family $T_{2n+8, m}$, and Theorem 2.3 ($\lim_{m\to\infty} LC(T_{2n+8, m}) = 0$ with $LC(T_{2n+8, m}) > 0$) |
| `Papers/arxiv_2203_07710/EnvelopeAndBounds.lean` | Lemmas 2.4--2.5 (Dirichlet-kernel cosine sums), Theorem 2.6 (closed-form envelope for $b_j = 1$, eq. (11)), Theorem 2.8 (lower/upper bounds for $LC(H_{2n+2m-2}) = LC(P_{m,1})$), Corollary 2.9 (adherent points in $[2/\pi^2, 2/(3\pi)]$), and exact Table 2 values for $P(2,1)$ and $P(1,3)$ |

## Correspondence with the Paper

| Paper Item (`LimitRatio.tex`) | Lean Declaration (`Papers.arxiv_2203_07710.*`) |
| --- | --- |
| Root counts $I(P), U(P), E(P)$, $C(P)$ (Sec. 1) | `innerRootCount`, `unimodularRootCount`, `outerRootCount`, `nonunimodularRatio`, `innerRootCount_eq_outerRootCount_of_isSelfReciprocal`, `nonunimodularRatio_eq_outer_div_half` |
| Polynomial family $P_{2n+2l}$ (eq. (1)) | `seqPoly`, `seqPoly_natDegree`, `seqPoly_isSelfReciprocal`, `seqPoly_l1Norm_le` |
| Theorem 1.1 (Erdős--Turán, `thmErdTur`) | `thm_erdos_turan` |
| Theorem 2.1 (`ThmLimit`) | `thm_limit_tendsto`, `limitRatio_eq_limitRatioIntegral`, `thm_limit` |
| Definition 2.2 ($LC(P_{2n+2l})$) | `limitRatio`, `limitRatio_eq` |
| Example 2 (`ExmLimit0`) & eqs. (9)--(10) | `salemPoly1`, `isSalem_salemGamma`, `salemB`, `salemPolyM_eq_prod`, `salemSeqPoly`, `envelope_salemB_eq`, `tendsto_salem_discriminant` |
| Theorem 2.3 (`ThmLimit0`) | `limitRatio_salem_pos`, `limitRatioIntegral_salem_le`, `thm_limit_zero`, `thm_limit_zero_salemSeqPoly` |
| Lemma 2.4 (`lemmaCOdd`) | `lemma_cos_odd` |
| Lemma 2.5 (`lemmaCEven`) | `lemma_cos_even` |
| Theorem 2.6 (`ThmEnvelB1`, eq. (11)) | `sin_half_mul_envelope_ones`, `thm_envelope_ones` |
| Definition 2.7 ($P_{A,B}(x,y)$) & Example 3 | `phiPoly`, `boydMossinghoffPoly`, `seqPolyH`, `boydMossinghoffPoly_eval_eq_seqPolyH` |
| Theorem 2.8 (`ThmFig1`) | `sum_sin_arithmetic`, `bounds_limitRatioIntegral_H`, `thm_bounds_H` |
| Corollary 2.9 (Adherent points) | `tendsto_lowerBound_H`, `tendsto_upperBound_H`, `cor_adherent_bounds` |
| Conjecture 2.1 (eq. (14), `eq:LimPm1`) | `ConjectureExistsLimitP`, `conjectureExistsLimitP_iff` (stated as `Prop` definition) |
| Section 3 eqs. (15)--(16) & Riemann sum | `limitRatio_eq_integral_nondegenerate`, `limitRatio_eq_unit_integral`, `limitRatio_eq_unit_integral_nondegenerate`, `tendsto_riemannSum_limitIndicator`, `counterexample_eq_Cint_degenerate` |
| Table 2 rows (2) and (2') ($P(2,1)$, $P(1,3)$) | `limitRatio_P21`, `limitRatio_P13` |
| Conjecture 3.1 (Lehmer-type gap) | `ConjectureLehmerGap`, `conjectureLehmerGap_iff` (stated as `Prop` definition) |

## Formalization Context

- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Theorem 1.1 (Erdős--Turán) is derived directly from the proved discrepancy theorem
  in `PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy`.
- **Minor boundary discrepancy in eq. (15)**: See `## Formalization Notes` for a degenerate-case boundary
  discrepancy in eq. (15) (`LimitRatio.tex:546-556`, label `eq:Cint`) when $|E(t)| \equiv |f_2(t)|$, its formal
  counterexample `counterexample_eq_Cint_degenerate`, and the adjusted formulations (`limitRatioIntegral`
  using strict inequality `<`, and `limitRatio_eq_integral_nondegenerate` under the non-degeneracy
  condition $\exists t, |E(t)| \ne |f_2(t)|$).
- **Numerical tables**: Section 3 contains empirical floating-point approximations in Table 2
  computed via the Riemann-sum algorithm; the formalization proves the convergence of that
  Riemann-sum algorithm (`tendsto_riemannSum_limitIndicator`) and exact closed-form limit ratios
  for $P(2,1)$ and $P(1,3)$ (`limitRatio_P21`, `limitRatio_P13`).
- **Open conjectures**: The paper states two open conjectures (existence of $\lim_{m\to\infty}
  LC(P_{m,1})$ and a Lehmer-type gap conjecture for bounded coefficients), formalized as `Prop`
  definitions `ConjectureExistsLimitP` and `ConjectureLehmerGap` rather than proved claims.
