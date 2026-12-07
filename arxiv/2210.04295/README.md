# Formalization of `arXiv:2210.04295v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization (under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) of the compiled mathematical definitions, lemmas, tables,
remarks, and main theorems of Sergiy Borodachov, *Absolute Minima of Potentials of Certain Regular
Spherical Configurations* (`arXiv:2210.04295v1`, Journal of Approximation Theory 2023).

## Source & Attribution

- **Title**: *Absolute Minima of Potentials of Certain Regular Spherical Configurations*
- **Author(s)**: Sergiy Borodachov
- **Copyright**: Copyright © 2023 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04295 (`arXiv:2210.04295v1`, `arXiv:2210.04295`);
  DOI: https://doi.org/10.1016/j.jat.2023.105930; *Journal of Approximation Theory* (2023), 105930
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Notes

- **Scope**: All compiled sections and results of `main.tex`
  (`arXiv:2210.04295v1`) are formalized in `namespace Papers.arxiv_2210_04295` under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled `%`-commented draft lines
  (`main.tex:732-805`, Leech lattice sketch) are outside the compiled paper and not included.
- **Errata and repair**: Lemma 4.3(iii) in `main.tex:398-446` omits node ordering while stating
  $c_i, d_i \in (t_1, t_i)$. See [Formalization Notes](#formalization-notes) for the formal counterexample
  (`Papers.arxiv_2210_04295.newtonHermite_literal_unordered_counterexample`), the sharp
  unordered repair (`newtonHermite_coeffs_deriv_unordered`), and the ordered recovery
  (`newtonHermite_coeffs_deriv_strictMono`) used in Lemma 4.4 and all downstream theorems.

## Module Map

- `Papers/arxiv_2210_04295.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2210_04295/Defs.lean` — Normalized spherical Gegenbauer polynomials
  `gegenbauerPoly`, probability weight `gegenbauerWeight`, weighted inner product `gegenbauerInner`,
  configuration invariants (`indexSet`, `dotProductSet`, `IsAntipodal`, `potential`,
  `minPotentialSet`), and explicit configurations $\overline{\omega}_{12}$,
  $\overline{\omega}_{20}$, $E_8$ coordinate lattice, $\overline{\omega}_{240}$, and
  $\overline{\omega}_{2160}$.
- `Papers/arxiv_2210_04295/HermiteInterp.lean` — Newton-form Hermite interpolation and iterated
  Rolle remainder (Lemma 4.3(i)–(iv)), `EReal` bounds on $[-1, 1]$, and the Lemma 4.3(iii)
  counterexample and repairs.
- `Papers/arxiv_2210_04295/GegenbauerPos.lean` — Gegenbauer inner-product API, leading and
  subleading coefficient ratios (Lemma 4.1), and positivity against $Q_0, Q_1, Q_2$ (Lemma 4.2).
- `Papers/arxiv_2210_04295/DesignCriterion.lean` — Orthogonal polynomial majorant (Lemma 4.4),
  single-sum vs. double-sum spherical design equivalence (Lemma 4.5), antipodal odd-index rule,
  and the Section 2 spherical $m$-design criterion (`isSphericalDesign_iff_Icc_subset_indexSet`).
- `Papers/arxiv_2210_04295/GegenbauerDesign.lean` — General potential minimization theorem
  (Theorem 3.1), antipodal simplification and ratio identification (Remark 3.2), and joint
  non-vacuity witness on $S^1$.
- `Papers/arxiv_2210_04295/IcosaDodecaRaw.lean` — 3D Euclidean symmetries, golden-ratio
  identities, unnormalized configurations $A, B$, and raw dot-product characterizations
  (Lemmas 5.1 and 6.1).
- `Papers/arxiv_2210_04295/IcosaDodeca.lean` — Normalized $S^2$ dot-product spectra (Lemmas 5.2
  and 6.2), antipodality, universal potential sums, node sum-of-squares check ($4/3 < 28/15$), and
  Table 1 design strengths ($5$, sharp at $6$) and non-trivial indexes ($8, 14$) for
  $\overline{\omega}_{12}$ and $\overline{\omega}_{20}$.
- `Papers/arxiv_2210_04295/IcosaDodecaMain.lean` — Absolute minimum potential theorems for the
  regular icosahedron (Theorem 3.3) and regular dodecahedron (Theorem 3.4).
- `Papers/arxiv_2210_04295/E8Lattice.lean` — $E_8$ coordinate lattice bridge to
  `TauCeti.IntegralLattice.checkerboardPlusLattice 8`, cardinalities ($240$ and $2160$), minimal
  norm bound, antipodality, signed-permutation symmetries, and universal dot-product sum.
- `Papers/arxiv_2210_04295/E8Spectrum.lean` — Dual $\overline{\omega}_{2160}$ dot-product
  spectrum, five-value lower bound and equality locus (Lemma 7.1), Table 1 indexes and sharpness
  ($8 \notin \mathcal{I}_7(\overline{\omega}_{240})$), and node sum-of-squares check ($5/4 < 15/8$).
- `Papers/arxiv_2210_04295/E8Main.lean` — Absolute minimum potential theorem for
  $\overline{\omega}_{240}$ attained at $\overline{\omega}_{2160}$ (Theorem 3.5) and Table 1
  spherical $7$-design characterization (sharp at $8$).

## Formalization Notes

This document records statement discrepancies identified during the Lean 4 formalization of Sergiy
Borodachov, *Absolute Minima of Potentials of Certain Regular Spherical Configurations*
(`arXiv:2210.04295v1`, J. Approx. Theory 2023), together with the formal counterexample and sharp
repair proving all downstream results.

### 1. Interval of the Mean-Value Points in Lemma 4.3(iii) (`main.tex:398-446`)

- **Source statement**: Lemma 4.3 (`interp`, `main.tex:398-446`) assumes only that $t_1, \dots, t_m \in \mathrm{int}\,I$ ($m \ge 2$) are pairwise
  distinct nodes (without assuming $t_1 < \dots < t_m$), and part (iii) states that for every
  $i = 2, \dots, m$, there exist $c_i, d_i \in (t_1, t_i)$ such that
  $$
  a_i = \frac{f^{(2i-2)}(c_i)}{(2i-2)!}
  \quad\text{and}\quad
  b_i = \frac{f^{(2i-1)}(d_i)}{(2i-1)!}.
  $$
- **Discrepancy**: Without an ordering assumption on $t_1, \dots, t_m$, the open interval
  $(t_1, t_i)$ can be empty (when $t_i < t_1$), and even the symmetric open interval
  $(\min(t_1, t_i), \max(t_1, t_i))$ need not contain $c_i$ or $d_i$ when intermediate nodes
  $t_2, \dots, t_{i-1}$ lie outside that interval. Specifically, for $m = 3$, $I = [-3, 3]$,
  ordered-pair-violating nodes $(t_1, t_2, t_3) = (0, 2, -1)$, and $f(u) = \max(u, 0)^7$
  (which is continuous on $I$ and $6$-times differentiable on $\mathrm{int}\,I = (-3, 3)$), the
  unique Newton-form Hermite coefficients satisfy $a_3 = 208 / 9 > 0$ and $b_3 = 176 / 27 > 0$,
  whereas both $(t_1, t_3) = (0, -1) = \emptyset$ and $(\min(t_1, t_3), \max(t_1, t_3)) = (-1, 0)$
  contain only points where $f^{(4)}$ and $f^{(5)}$ vanish identically.
- **Formal counterexample**: Proved under standard Lean axioms in
  `Papers.arxiv_2210_04295.newtonHermite_literal_unordered_counterexample`
  (`Papers/arxiv_2210_04295/HermiteInterp.lean`).
- **Sharp repair and downstream impact**:
  1. For arbitrary distinct nodes $t_1, \dots, t_m \in U$ ($U$ open and convex), the mean-value
     points satisfy $c_i, d_i \in (\min_{1 \le j \le i} t_j, \max_{1 \le j \le i} t_j)$; this is
     proved in `Papers.arxiv_2210_04295.newtonHermite_coeffs_deriv_unordered`.
  2. When the nodes are ordered ($t_1 < \dots < t_m$, i.e. `StrictMono t`), we recover
     $c_i, d_i \in (t_1, t_i)$ verbatim in
     `Papers.arxiv_2210_04295.newtonHermite_coeffs_deriv_strictMono`. Because Lemma 4.4 and
     Theorem 3.1 assume $-1 < t_1 < \dots < t_m < 1$, all downstream results in the paper hold
     with no added hypotheses.

### 2. Realization Hypothesis in Remark 3.2 (`main.tex:194-201`)

- **Source statement**: Remark 3.2 (`main.tex:194-201`) states that when $\omega_N$ is antipodal
  in Theorem 3.1, the node conditions `\eqref{sumsq}` simplify to
  $\sum_{i=1}^m t_i^2 < \frac{m(2m-1)}{4m+d-3}$.
- **Discrepancy**: Theorem 3.1 only requires $\mathcal{D} \neq \emptyset$, i.e., there exists
  $x^\ast \in S^d$ with $D(x^\ast, \omega_N) \subseteq \{t_1, \dots, t_m\}$. When
  $D(x^\ast, \omega_N)$ is a proper subset of $\{t_1, \dots, t_m\}$, antipodality of $\omega_N$
  forces $D(x^\ast, \omega_N)$ to be symmetric around $0$, but does not force the full node set
  $\{t_1, \dots, t_m\}$ to be symmetric around $0$ (so $\sum_{i=1}^m t_i = 0$ and $t_m > 0$ need
  not hold if unused nodes are present).
- **Formalization**: `Papers.arxiv_2210_04295.antipodal_sumsq_iff`
  (`Papers/arxiv_2210_04295/GegenbauerDesign.lean`) adds the surjectivity/realization hypothesis
  `hreal : ∃ xstar : UnitSphere d, dotProductSet xstar ω = Set.range t`, which ensures that
  $\{t_1, \dots, t_m\}$ is symmetric around $0$ and yields $\sum_{i=1}^m t_i = 0$ and $t_m > 0$.
  In all applications in the paper (Theorems 3.3, 3.4, and 3.5), every dual configuration point
  realizes all $m$ nodes ($m = 4$ for icosahedron/dodecahedron and $m = 5$ for $E_8$), so `hreal`
  holds.
