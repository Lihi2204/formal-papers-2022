# Evolutionary Behavior in a Two-Locus System (`arXiv:2210.00247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of A. M. Diyorov and U. A. Rozikov,
*"Evolutionary behavior in a two-locus system"* (`arXiv:2210.00247v1`).

## Formalization Notes

Source audited: A. M. Diyorov and U. A. Rozikov, *"Evolutionary behavior in a two-locus system"*,
`arXiv:2210.00247v1` (`main.tex`).

All numbered results in the paper (Lemma 1 and Theorem 1) and the linkage-equilibrium limit in
Section 3 hold without modification under Section 2's standing assumptions $a, b \in [0, 1]$ and
$a + b \ne 0$. We record one minor boundary-case note in an intermediate inequality inside the
proof of Theorem 1:

### 1. Boundary Equality at $(a, b) = (1, 1)$ in the Proof of Theorem 1 (`main.tex:297`)

- **Source location**: `arXiv:2210.00247v1`, Section 2, Proof of Theorem 1
  (`main.tex`, line 297, immediately after Eq. `(2.3)`).
- **Source statement**:
  > *"For any $a, b \in [0, 1]$, $a + b \ne 0$, $\alpha \in (0, 1)$ we have
  > $0 < (1 - \alpha) a + \alpha b < 1$, therefore, $0 < \lambda_2 < 1$."*
- **Observation**: At the boundary parameter corner $a = 1$, $b = 1$ (which satisfies
  $a, b \in [0, 1]$ and $a + b = 2 \ne 0$), one has $(1 - \alpha) \cdot 1 + \alpha \cdot 1 = 1$ and
  $\lambda_2 = 1 - (1 - \alpha) a - \alpha b = 0$ for every $\alpha \in (0, 1)$. Thus the upper
  inequality $(1 - \alpha) a + \alpha b \le 1$ and the lower bound $0 \le \lambda_2$ are non-strict
  at $(a, b) = (1, 1)$, with strict inequality $0 < \lambda_2$ holding if and only if
  $(a, b) \ne (1, 1)$.
- **Impact on main results**: None. Since $|\lambda_2| = 0 < 1$ and $\lambda_2 = 0 \ne 1 = \lambda_1$
  still hold at $(a, b) = (1, 1)$, the Cayley–Hamilton power identity (`main.tex:308`), the matrix
  limit (`main.tex:314–317`), the planar limit (Eq. `(2.5)`, `main.tex:321`), Lemma 1
  (`main.tex:324–330`), and Theorem 1 (`main.tex:243–254`) all remain valid verbatim
  across the entire parameter region $a, b \in [0, 1]$, $a + b \ne 0$ (at $a = b = 1$, the trajectory
  reaches its linkage-equilibrium limit in a single generation).
- **Lean counterexample and amended statements** (`Papers/arxiv_2210_00247/PlanarReduction.lean`):
  - Boundary witness at $(a, b, \alpha) = (1, 1, 1 / 2)$:
    `Papers.arxiv_2210_00247.not_secondEigenvalue_pos_one_one` (verifying $1 \in [0, 1]$,
    $1 + 1 \ne 0$, $1 / 2 \in (0, 1)$, `limitDenom 1 1 (1 / 2) = 1`, and
    `¬ 0 < secondEigenvalue 1 1 (1 / 2)`).
  - Universal sharp bounds across all $a, b \in [0, 1]$, $a + b \ne 0$, $\alpha \in (0, 1)$:
    `Papers.arxiv_2210_00247.limitDenom_mem_Ioc` ($0 < (1 - \alpha) a + \alpha b \le 1$) and
    `Papers.arxiv_2210_00247.secondEigenvalue_mem_Ico` ($0 \le \lambda_2 < 1$).
  - Exact strictness equivalence: `Papers.arxiv_2210_00247.secondEigenvalue_pos_iff`
    ($0 < \lambda_2 \iff (a, b) \ne (1, 1)$).

## Source & Attribution

- **Title**: *Evolutionary behavior in a two-locus system*
- **Authors**: A. M. Diyorov and U. A. Rozikov
- **Public-Domain Dedication**: Dedicated to the public domain by the authors (2022) under the
  CC0 1.0 Universal Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.00247 (`arXiv:2210.00247v1`, `main.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (full legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties
  or conditions of any kind (see Section 4(b) of the CC0 1.0 legal code at
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2210_00247.lean` and
  `Papers/arxiv_2210_00247/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with
  the original authors is implied.

## Mathematical Scope

- **Coverage**: Covers the entire compiled paper (`Abstract` and Sections 1–3 of
  `arXiv:2210.00247v1`) on the canonical 3-dimensional standard simplex
  `Convexity.StdSimplex ℝ (Fin 4)`:
  1. Two-parameter gamete evolution operator $W : S^3 \to S^3$ (Eq. `(1.1)`), quadratic stochastic
     operator (QSO) polynomial form (Eq. `(1.2)`, Remark 1), and explicit symmetric non-Volterra
     cubic stochastic heredity tensor built on `PaperLib.Dynamics.QuadraticStochastic.Basic`.
  2. Identity degeneration at $a = b = 0$ (Remark 2), linkage-equilibrium fixed-point locus
     $\mathrm{Fix}(W) = \{t \in S^3 \mid y u - x v = 0\}$ for $a + b \ne 0$, Segre bijection
     $[0, 1] \times [0, 1] \simeq \mathrm{Fix}(W)$ establishing continuum cardinality
     `Cardinal.mk (Function.fixedPoints (twoLocusOp ha hb)) = Cardinal.continuum`, and
     non-hyperbolicity of every fixed point via a 2-dimensional unit-eigenvalue subspace of the
     simplex tangent hyperplane.
  3. Invariant slice foliation $S^3 = \bigcup_{\alpha \in [0, 1]} X_\alpha$, identity restriction
     on $X_0$ and $X_1$, planar linear reduction $W_\alpha$ and matrix $M_\alpha$ on
     $[0, \alpha] \times [0, 1 - \alpha]$ (Eqs. `(2.1)`–`(2.5)`), Cayley–Hamilton matrix powers
     $M_\alpha^n$, **Lemma 1**, **Theorem 1** (Parts 1 and 2), and the invariant-chord unique
     fixed-point convergence statement from the Abstract (both under $a + b \ne 0$ and
     unconditionally for all $a, b \in [0, 1]$).
  4. Biological linkage-equilibrium interpretation (Section 3): exact geometric decay
     $D(t_n) = \lambda_2^n D(t_0)$ and $\lim_{n \to \infty} (y_n u_n - x_n v_n) = 0$ for every
     initial gamete distribution $t_0 \in S^3$.
- **Formalization notes**: See [Formalization Notes](#formalization-notes) for a minor boundary-case note on the
  intermediate inequality $0 < \lambda_2 < 1$ (`main.tex:297`) at $(a, b) = (1, 1)$, where
  $\lambda_2 = 0$ while Lemma 1 and Theorem 1 continue to hold without change.

## Section-to-Module Mapping

Umbrella module: [`Papers/arxiv_2210_00247.lean`](Papers/arxiv_2210_00247/)
(`Papers.arxiv_2210_00247`, declarations in `namespace Papers.arxiv_2210_00247`).

| Module | Source section (`main.tex`) | Principal Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_00247/Defs.lean`](Papers/arxiv_2210_00247/Defs.lean) | Abstract (`line 172`), Section 1 (Eq. `(1.1)`, Remark 1, Eq. `(1.2)`, `lines 179–229`), Section 2 (`lines 230–241`) | `linkageDisequilibrium`, `twoLocusVec`, `twoLocusOp`, `weights_iterate_twoLocusOp`, `twoLocusQSOForm`, `twoLocusCubic`, `isCubicStochastic_twoLocusCubic`, `isQuadraticStochasticOp_twoLocusOp`, `not_isVolterraCubic_twoLocusCubic`, `twoLocusOp_zero_zero`, `mem_fixedPoints_twoLocusOp_iff`, `segreEquivFixedPoints`, `mk_fixedPoints_twoLocusOp`, `nonhyperbolic_of_mem_fixedPoints_twoLocusOp` |
| [`Papers/arxiv_2210_00247/PlanarReduction.lean`](Papers/arxiv_2210_00247/PlanarReduction.lean) | Section 2 (Eqs. `(2.1)`–`(2.5)`, `lines 274–323`) | `reducedBox`, `reducedMatrix`, `reducedOp`, `mapsTo_reducedOp_reducedBox`, `fixedPoints_reducedOp_inter_reducedBox`, `limitDenom`, `secondEigenvalue`, `charpoly_reducedMatrix`, `secondEigenvalue_mem_Ico`, `secondEigenvalue_pos_iff`, `not_secondEigenvalue_pos_one_one`, `reducedMatrix_pow`, `reducedLimitMatrix`, `tendsto_reducedMatrix_pow`, `tendsto_reducedOp_iterate` |
| [`Papers/arxiv_2210_00247/LimitPoints.lean`](Papers/arxiv_2210_00247/LimitPoints.lean) | Abstract (`lines 172–173`), Section 2 (Theorem 1, $X_\alpha$, Lemma 1, `lines 243–273, 324–334`), Section 3 (`lines 335–349`) | `invariantSlice`, `mapsTo_twoLocusOp_invariantSlice`, `iUnion_invariantSlice_Icc`, `sliceProj_iterate_twoLocusOp`, `exists_invariantSlice_tendsto_of_notMem_zero_union_one`, `isFixedPt_twoLocusOp_of_mul_eq_zero`, `interiorLimit`, `tendsto_iterate_twoLocusOp_of_mul_ne_zero`, `twoLocusOp_trajectory_dichotomy`, `exists_invariantSet_unique_fixedPoint_tendsto`, `exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc`, `tendsto_linkageDisequilibrium_iterate_zero`, `sampleGameteState_nonvacuity` |

## Reusable `PaperLib` Infrastructure

- `PaperLib.Dynamics.QuadraticStochastic.Basic`: cubic stochastic heredity tensors, homogeneous
  quadratic maps, simplex QSOs on `Convexity.StdSimplex`, canonical symmetrization, continuity and
  fixed-point limits, Volterra vertex invariance, and Mendelian state-lumping preservation.
- `PaperLib.Dynamics.QuadraticStochastic.SpectralPower`: two-by-two Cayley–Hamilton power
  identities, distinct-eigenvalue power formulas, and contracting spectral projections.

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Dynamics.QuadraticStochastic.Basic \
  PaperLib.Dynamics.QuadraticStochastic.SpectralPower Papers.arxiv_2210_00247
lake exe runLinter --no-build \
  PaperLib.Dynamics.QuadraticStochastic.Basic \
  PaperLib.Dynamics.QuadraticStochastic.SpectralPower Papers.arxiv_2210_00247
lake env .lake/build/bin/module-system \
  PaperLib.Dynamics.QuadraticStochastic.Basic \
  PaperLib.Dynamics.QuadraticStochastic.SpectralPower Papers.arxiv_2210_00247
```
