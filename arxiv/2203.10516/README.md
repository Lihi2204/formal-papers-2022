# Formalization of *Skew Dyck paths without up--down--left* (`arXiv:2203.10516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger's paper *Skew Dyck paths without up--down--left*
(`arXiv:2203.10516v1`), enumerating skew Dyck paths avoiding contiguous `up--down--left` subwords,
their refined enumeration by the number of `up--down--left` (`up--down--red`) occurrences, and the
dominant-singularity asymptotics of the excursion sequence (OEIS A128729 and A128728).

## Formalization Notes

The notes below record one minor statement discrepancy encountered while formalizing Helmut Prodinger,
*Skew Dyck paths without up--down--left* (`arXiv:2203.10516v1`).

---

### 1. Real-Coefficient Characterization of the Kernel Root $u_1$ in Theorem 1

* **Source location**: `arXiv:2203.10516v1`, Section 2, Theorem 1 (`main.tex`, lines 395–405,
  specifically line 404).
* **Source statement**: Theorem 1 states that the generating function of skew Dyck paths without
  `up--down--left` ending on level $k$ is $\frac{1 - z u_1}{z^2 u_1^k}$, where
  $$u_1 = \frac{1}{z} - z - z^3 - 2 z^5 - 6 z^7 - 20 z^9 - 71 z^{11} - 262 z^{13} - \cdots$$
  "is the solution of the algebraic equation $-u^2 + z u^3 + 2 z u - u^2 z^2 - u z^3 - z^4 = 0$
  that does not contain imaginary numbers in its series expansion around $z = 0$. Equivalently, the
  other solutions $u_2$, $u_3$ are such that $1 / (u - u_2)$ and $1 / (u - u_3)$ have no power
  series expansion around $(0, 0)$."
* **Note**: Over $\mathbb{Q}\mathopen{(\!(}z\mathclose{)\!)} \subset
  \mathbb{C}\mathopen{(\!(}z\mathclose{)\!)}$, the kernel cubic factors completely into three
  distinct rational Laurent series (`Papers.arxiv_2203_10516.kernelPoly_factorization` in
  `Papers/arxiv_2203_10516/AlgebraicCurve.lean`):
  $$u_1(z) = z^{-1} - z - z^3 - 2 z^5 - \cdots \in \mathbb{Q}\mathopen{(\!(}z\mathclose{)\!)}, \qquad
    u_2(z) = 2 z + \frac{1}{2} z^3 + \cdots \in \mathbb{Q}\llbracket z \rrbracket, \qquad
    u_3(z) = \frac{1}{2} z^3 + \cdots \in \mathbb{Q}\llbracket z \rrbracket.$$
  (Imaginary quantities such as $\sqrt{-3}$ appear when expressing the roots via Cardano's cubic
  radicals in the *casus irreducibilis*, but cancel out in all three Laurent expansions at $z = 0$.)
  Consequently, $u_2$ and $u_3$ also have zero imaginary part in every coefficient of their series
  expansions around $z = 0$, while $\frac{1 - z u_2}{z^2} = z^{-2} - 2 - \cdots$ is not a formal
  power series and does not equal the level-$0$ excursion generating function
  $1 + z^2 + 2 z^4 + 6 z^6 + \cdots$.
* **Lean counterexample**: `Papers.arxiv_2203_10516.exists_real_coeff_kernelCubic_root_ne_u1`
  (`Papers/arxiv_2203_10516/AvoidKernel.lean`) exhibits $u_2 \in \mathbb{C}\mathopen{(\!(}z\mathclose{)\!)}$
  satisfying $-u^2 + z u^3 + 2 z u - u^2 z^2 - u z^3 - z^4 = 0$ with `(u.coeff n).im = 0` for all
  $n \in \mathbb{Z}$, $u \neq u_1$, and $\frac{1 - z u}{z^2} \neq \sum_{m \ge 0} a_{m,0} z^m$.
* **Formalized statement**: The second ("Equivalently, ...") characterization given in Theorem 1 holds
  verbatim and uniquely singles out $u_1$: over any field $K$ of characteristic zero, $u_1$ is the
  unique solution $u \in K\mathopen{(\!(}z\mathclose{)\!)}$ of
  $-u^2 + z u^3 + 2 z u - u^2 z^2 - u z^3 - z^4 = 0$ such that the linear factor $u_{\mathrm{var}} - u$
  admits a bivariate power-series inverse in $(K\llbracket z \rrbracket)\llbracket u_{\mathrm{var}} \rrbracket$
  (`Papers.arxiv_2203_10516.eq_kernelRootU1_iff_bivariate_inv`, complemented by
  `Papers.arxiv_2203_10516.not_exists_bivariate_inv_X_sub_C_kernelRootU2` and
  `Papers.arxiv_2203_10516.not_exists_bivariate_inv_X_sub_C_kernelRootU3`), and for this unique root the
  level-$k$ generating function equals $\frac{1 - z u_1}{z^2 u_1^k}$ for every $k \in \mathbb{N}$
  (`Papers.arxiv_2203_10516.avoidLevelGF_laurent_eq` and `Papers.arxiv_2203_10516.avoidGeomLevelGF_laurent_eq`).

## Source & Attribution

* **Title**: *Skew Dyck paths without up--down--left*
* **Author**: Helmut Prodinger
* **Copyright**: Copyright © 2022 Helmut Prodinger (retained under the source license below)
* **Source**: https://arxiv.org/abs/2203.10516 (formalized version: `arXiv:2203.10516v1`, 20 March
  2022)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set
  forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2203_10516/` (together
  with `Papers/arxiv_2203_10516.lean`, and `README.md`) constitute an AI-generated
  formalization adapted from the source preprint `arXiv:2203.10516v1`, translating its mathematical
  definitions, constructions, statements, and proofs into Lean 4. No endorsement by or affiliation
  with the original author is implied.

## Scope

All sections of `arXiv:2203.10516v1` — Section 1 (including the 3-layer and 4-layer state-transition
graphs of Figures 1 and 2), Section 2 (including Theorem 1, the OEIS A128729 cubic equation, the
second-order linear differential equation, the fourth-order polynomial recurrence, and the
*Asymptotics* subsection), and Section 3 (refined counting of `up--down--red` configurations and the
OEIS A128728 cubic equation) — are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven
conjecture hypotheses.

## Module Overview

| Source section (`arXiv:2203.10516v1`) | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2203_10516.lean` | Public re-export of all paper modules |
| Section 1 (Figures 1 & 2, lines 111–309) | `Papers/arxiv_2203_10516/Defs.lean` | Planar 2D skew Dyck walks in `ℤ × ℤ`, edge/vertex non-self-overlapping equivalence with `[.up, .left]` / `[.left, .up]` avoidance, UDL-preserving bijections to the red-black Dyck model, parity invariants, and 3-layer / 4-layer state automata and step recurrences |
| Sections 2 & 3 (algebraic curve & ODE, lines 354–446, 517–553) | `Papers/arxiv_2203_10516/AlgebraicCurve.lean` | Formal power series `skewRefinedHalfSeries` and `skewAvoidHalfSeries`, universal cubic uniqueness, Laurent roots $u_1, u_2, u_3$ and complete cubic factorizations, bivariate invertibility of $u - u_1$ vs non-invertibility of $u - u_2, u - u_3$, second-order linear ODE, fourth-order polynomial recurrence, and D-finiteness |
| Section 2 (kernel method & Theorem 1, lines 311–446) | `Papers/arxiv_2203_10516/AvoidKernel.lean` | Level-$n$ and bivariate generating functions, Cramer system, kernel cancellation of $(u - u_2)(u - u_3)$, closed forms for $g_0, h_0, k_0$, level-$k$ generating function $\frac{1 - z u_1}{z^2 u_1^k}$, unique root characterization, and OEIS A128729 identification with `skewDyckAvoidSeq` |
| Section 2 (*Asymptotics*, lines 447–471) | `Papers/arxiv_2203_10516/Asymptotics.lean` | Singular-locus classification establishing $(z_0, S_0) = (\frac{2}{11}(3\sqrt{3} - 4), 1 + \frac{\sqrt{3}}{2})$ as the unique closest singularity to $0$, slit-plane genus-0 analytic uniformization across $z_0$, local square-root expansions as $z \to z_0^-$, and $[z^n] S(z) \sim \sqrt{2 + \frac{8}{9}\sqrt{3}}\,\frac{1}{2\sqrt{\pi}}\,(2 + \frac{3}{2}\sqrt{3})^n n^{-3/2}$ |
| Section 3 (counting `up--down--red`, lines 472–553) | `Papers/arxiv_2203_10516/RefinedKernel.lean` | $t$-weighted counting polynomials, refined 4-layer recurrences and trivariate system, cancellation over $\mathbb{Q}(t)\mathopen{(\!(}z\mathclose{)\!)}$, $t$-dependent $g_0, h_0, k_0$, triple generating function $\frac{u_1(z u_1 - 1)}{z^2(u - u_1)}$, level-$k$ formula, and OEIS A128728 identification |

## Highlighted Declarations

* **2D lattice walks & red-black bijection**: `Papers.arxiv_2203_10516.GeometricSkewDyckPath`,
  `Papers.arxiv_2203_10516.nodup_skewDyckEdges_iff_avoidsGeomOverlapSubword`,
  `Papers.arxiv_2203_10516.geometricSkewDyckPathEquiv`, `Papers.arxiv_2203_10516.avoidGeomUDLSkewDyckPathEquiv`.
* **Level-$k$ enumeration & OEIS A128729**: `Papers.arxiv_2203_10516.avoidLevelGF_laurent_eq`,
  `Papers.arxiv_2203_10516.avoidGeomLevelGF_laurent_eq`, `Papers.arxiv_2203_10516.eq_kernelRootU1_iff_bivariate_inv`,
  `Papers.arxiv_2203_10516.coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq`,
  `Papers.arxiv_2203_10516.mk_skewDyckAvoidSeq_cubic`, `Papers.arxiv_2203_10516.skewAvoidHalfSeries_ode`,
  `Papers.arxiv_2203_10516.skewDyckAvoidSeq_recurrence`.
* **Dominant singularity & asymptotics**: `Papers.arxiv_2203_10516.norm_skewDomSingZ0_lt_of_singular`,
  `Papers.arxiv_2203_10516.isEquivalent_skewAvoidReal_sub_domSingS0`,
  `Papers.arxiv_2203_10516.isEquivalent_coeff_skewAvoidHalfSeries`,
  `Papers.arxiv_2203_10516.isEquivalent_skewDyckAvoidSeq`,
  `Papers.arxiv_2203_10516.isEquivalent_card_avoidGeomUDLSkewDyckExcursion`.
* **Refined `up--down--red` enumeration & OEIS A128728**:
  `Papers.arxiv_2203_10516.refinedTotalBivarGF_laurent_eq`, `Papers.arxiv_2203_10516.refinedLevelGF_laurent_eq`,
  `Papers.arxiv_2203_10516.coeff_coeff_skewRefinedHalfSeries_eq_card`,
  `Papers.arxiv_2203_10516.mk_skewLevelPoly_even_zero_cubic`.
