# Visibility Phenomena in Hypercubes (`arXiv:2204.03147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jayadev S. Athreya, Cristian Cobeli, and Alexandru Zaharescu, *Visibility phenomena in hypercubes* (`arXiv:2204.03147v1`, submitted 2022-04-06).

## Scope

All compiled theorems, propositions, lemmas, corollaries, and auxiliary constructions of `main.tex` are formalized inside `namespace Papers.arxiv_2204_03147` across the concrete leaf modules under `Papers/arxiv_2204_03147/`. In particular, the Kloosterman-sum estimates in Section 2 are proved from `PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound` under standard Lean axioms.

Six source discrepancies identified during formalization (in Section 1, Section 2.5, and Section 7) are documented with formal counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2204_03147/Defs.lean` | Sections 1, 2, 4, 5, 7 | Core carriers (`hypercubeLattice`, `toEuclidean`, `eucDist`, `normDist`, `IsVisible`, `visiblePairs`, `selfVisiblePolytopes`, `raySin`, `visualSpectrum`, `polytopeC`, `polytopeG`, `polytopeB`, `selfVisibleConst`, `fellerTornierConst`) and `isVisible_iff_no_interior_lattice_point` |
| `Papers/arxiv_2204_03147/PolytopeB.lean` | Section 2.5 | `isVisible_zero_pointB`, `isVisible_pointB` ($d \ge 4$), `exists_const_polytopeNormDist_pointB_interior`, `exists_const_polytopeNormDist_pointB`, `isLimitSet_dist_polytopeB`, `isLimitSet_visualSpectrumSelf_polytopeB`, plus counterexamples for Section 2.5 discrepancies |
| `Papers/arxiv_2204_03147/PolytopeC.lean` | Sections 2.1, 2.2.1, 2.3–2.4 | `isVisible_zero_pointC`, `isVisible_zero_pointG`, `isVisible_pointC_of_prime`, `isVisible_pointG`, `propositionC_set`, `isLimitSet_dist_polytopeC`, `isLimitSet_visualSpectrumSelf_polytopeC`, `sum_eucDist_sq_polytopeC` |
| `Papers/arxiv_2204_03147/InversesModPrime.lean` | Sections 2.1.2, 2.2.2 | `lehmer_ap_count`, `lehmer_interval_count`, `lehmer_residue_count` (Eq. (2.4)), `lemmaCor2003` (Lemma 2.1, Eq. (2.8)) |
| `Papers/arxiv_2204_03147/PolytopeCGDist.lean` | Sections 2.2.2, 2.2.3 | `eucDist_sq_pointG`, `polytopeNormDist_pointG`, `isLimitSet_dist_polytopeG`, `eucDist_sq_pointC_pointG`, `propositionCG`, `isLimitSet_dist_polytopeCG` |
| `Papers/arxiv_2204_03147/PolytopeCG.lean` | Sections 1, 2.1, 2.3, 2.4 | `isVisible_polytopeC_union_polytopeG_eventually`, `isLimitSet_visualSpectrumSelf_polytopeG`, `isLimitSet_visualSpectrum_polytopeCG`, `theoremCG` (Theorem 4, all 7 parts), `normAvgDistCG_asymp`, `tendsto_normAvgDistCG`, `isLimitSet_visualSpectrumSelf_hypercubeLattice` |
| `Papers/arxiv_2204_03147/OmegaCount.lean` | Section 3 | `sum_moebius_dvd_eq_ite_isVisible`, `card_visiblePairs_eq_sum_moebius`, `lemmaEstimateOmega` (Lemma 3.1) |
| `Papers/arxiv_2204_03147/FirstMoment.lean` | Section 4 | `congSqDiffSum_sub_bound`, `sum_visiblePairs_eucDist_sq`, `lemmaAvisOmega` (Lemma 4.1), `lemmaEstimateAvis` (Lemma 4.2) |
| `Papers/arxiv_2204_03147/SecondMoment.lean` | Section 5 | `secondMomentVis_eq_sub_sq`, `sum_visiblePairs_eucDist_pow_four_bound`, `lemmaEstimateM2vis` (Lemma 5.1) |
| `Papers/arxiv_2204_03147/DistanceConcentration.lean` | Sections 1, 6 | `scaled_secondMoment_about_sixth`, `chebyshev_normDist`, `theorem1` (Theorem 1), `theoremK11` (Theorem 5), `corollaryK11` (Corollary 2), `corollary1` (Corollary 1) |
| `Papers/arxiv_2204_03147/AngleConcentration.lean` | Sections 1, 6, 8 | `theorem2` (Theorem 3), `integral_sq_sub_unit_square`, `slln_normDist_uniform`, `slln_normDist_of_uniform_law` |
| `Papers/arxiv_2204_03147/SelfVisibleConst.lean` | Sections 1, 7 | Convergence, positivity, strict monotonicity of $\Lambda_{d, K}$, `selfVisibleConst_two` ($\Lambda_{d,2} = \zeta(d)^{-1}$), `selfVisibleConst_two_two` ($6/\pi^2$), `selfVisibleConst_two_three` (Feller–Tornier identity), `periodic_crt_box_bound` |
| `Papers/arxiv_2204_03147/SelfVisibleProb.lean` | Sections 1, 7 | `theoremSelfVisible` (Theorem 2), `tendsto_selfVisible_prob`, `selfVisible_eq_zero_of_gt`, `selfVisible_prob_one_eq`, `selfVisible_distinct_ratio_one`, `selfVisiblePolytopes_zero_eq_empty`, plus counterexamples for Section 1 and Section 7 discrepancies |

## Source & Attribution

- **Title**: *Visibility phenomena in hypercubes*
- **Author(s)**: Jayadev S. Athreya, Cristian Cobeli, Alexandru Zaharescu
- **Copyright**: Copyright © 2022 Jayadev S. Athreya, Cristian Cobeli, Alexandru Zaharescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03147v1 (`arXiv:2204.03147v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Below are the mathematical discrepancies observed in the compiled source `main.tex` of Jayadev S. Athreya, Cristian Cobeli, and Alexandru Zaharescu, *Visibility phenomena in hypercubes* (`arXiv:2204.03147v1`, submitted 2022-04-06), together with the formal counterexamples and sharp repaired statements proved in Lean 4.

### 1. Pairwise visibility of $\mathscr{B}$ at $d = 3$ (and omission of $d = 4$)

- **Location**: Section 2.5, `main.tex` line 1214.
- **Source statement**: *"If $d = 3$ or $d \ge 5$ the points of $\mathscr{B}$ are visible from one another."*
- **Discrepancy**: At $d = 3$, the vertices $\mathfrak{b}_0 = (0, 1, 0, 3)$ and $\mathfrak{b}_1 = (0, 1, 2, 1)$ have difference $(0, 0, -2, 2)$, whose coordinate greatest common divisor is $2 \ne 1$; their midpoint $(0, 1, 1, 2)$ lies strictly between them on the lattice segment. Conversely, at $d = 4$ (omitted in the source), all distinct pairs of vertices in $\mathscr{B}$ are mutually visible.
- **Counterexample**: `Papers.arxiv_2204_03147.not_isVisible_pointB_three_zero_one` in `Papers/arxiv_2204_03147/PolytopeB.lean`.
- **Sharp repair**: `Papers.arxiv_2204_03147.isVisible_pointB` proves mutual visibility of all distinct vertices $\mathfrak{b}_j, \mathfrak{b}_k \in \mathscr{B}$ for every $d \ge 4$.

### 2. Boundary error term in the normalized distance formula for $\mathscr{B}$

- **Location**: Section 2.5, Eq. (2.23), `main.tex` lines 1219–1223.
- **Source statement**: $\mathfrak{d}_d(\mathfrak{b}_j, \mathfrak{b}_k) = |k - j| / d + O(1/d)$ for all $1 \le j, k \le d$.
- **Discrepancy**: Because the wrap-around convention $d + 1 = 0$ sets the $0$-th coordinate of $\mathfrak{b}_d$ to $0$ while $\mathfrak{b}_{d-1}$ has $0$-th coordinate $d - 1$, the squared Euclidean distance between $\mathfrak{b}_{d-1}$ and $\mathfrak{b}_d$ has an extra $(d - 1)^2$ contribution, making $\mathfrak{d}_d(\mathfrak{b}_{d-1}, \mathfrak{b}_d)$ of order $1/\sqrt{d}$ rather than $1/d + O(1/d)$.
- **Counterexample**: `Papers.arxiv_2204_03147.not_forall_const_polytopeNormDist_pointB_div` in `Papers/arxiv_2204_03147/PolytopeB.lean`.
- **Sharp repairs**:
  - `Papers.arxiv_2204_03147.exists_const_polytopeNormDist_pointB_interior` proves the $O(1/d)$ estimate uniformly for all interior indices $1 \le j, k \le d - 1$.
  - `Papers.arxiv_2204_03147.exists_const_polytopeNormDist_pointB` proves the uniform $O(1/\sqrt{d})$ estimate for all $0 \le j, k \le d$ (which suffices for the claimed limit set $[0, 1]$ in `isLimitSet_dist_polytopeB`).

### 3. Visual spectrum limit set of $\mathscr{B}$

- **Location**: Section 1 (`main.tex` lines 654–655) and Section 2.5 (`main.tex` lines 1235–1247).
- **Source statement**: The angle at the origin between $\mathfrak{b}_1$ and $\mathfrak{b}_{d-1}$ tends to $\pi/2$ as $d \to \infty$, and the limit of the visual spectrum $\sigma(\mathscr{B})$ is the full interval $[0, 1]$.
- **Discrepancy**: For every $1 \le k \le d$, the vector $\mathfrak{b}_k$ aligns with the main diagonal $(1, \dots, 1)$ up to norm $O(1)$ (or $O(d)$ in a single coordinate at $k = d$, versus diagonal norm $k \sqrt{d + 1}$). Consequently $\sin \angle(\mathfrak{b}_j, \mathfrak{b}_k) = O(1/\sqrt{d}) \to 0$ uniformly over all $1 \le j, k \le d$ (in particular $\sin \angle(\mathfrak{b}_1, \mathfrak{b}_{d-1}) \to 0$, not $1$). Meanwhile, $\mathfrak{b}_0 = (0, 1, 0, \dots, 0, d)$ is nearly orthogonal to the main diagonal, so $\sin \angle(\mathfrak{b}_0, \mathfrak{b}_k) \ge 1 - O(1/d) \to 1$ for every $1 \le k \le d$. Thus for sufficiently large $d$, $\sigma(\mathscr{B})$ has no elements in $(1/4, 3/4)$.
- **Counterexamples**: `Papers.arxiv_2204_03147.tendsto_raySin_pointB_one_pred` and `Papers.arxiv_2204_03147.not_mem_visualSpectrumSelf_polytopeB_mid` in `Papers/arxiv_2204_03147/PolytopeB.lean`.
- **Sharp repair**: `Papers.arxiv_2204_03147.isLimitSet_visualSpectrumSelf_polytopeB` proves that the limit set of $\sigma(\mathscr{B})$ as $d \to \infty$ is $\{0, 1\}$.

### 4. Self-visibility proportion at $N = 1$

- **Location**: Section 1, `main.tex` lines 473–477.
- **Source statement**: For $N = 1$ and $2 \le K \le 2^d$, $\#\Omega_K / \#\mathcal{W}^K = 1$.
- **Discrepancy**: Under the paper's definition $\Omega_K \subseteq \mathcal{W}^K$ with $\#\mathcal{W}^K = (N + 1)^{dK} = 2^{dK}$ and $\gcd(0, \dots, 0) = 0 \ne 1$, $K$-tuples with repeated vertices are excluded from $\Omega_K$. At $d = 2$, $N = 1$, $K = 2$, there are $4^2 = 16$ ordered pairs in $\mathcal{W}^2$, of which $4$ lie on the diagonal and $12$ are visible, giving $\#\Omega_2 / \#\mathcal{W}^2 = 3/4 \ne 1$.
- **Counterexample**: `Papers.arxiv_2204_03147.selfVisible_prob_one_counterexample` in `Papers/arxiv_2204_03147/SelfVisibleProb.lean`.
- **Sharp repairs**:
  - `Papers.arxiv_2204_03147.selfVisible_prob_one_eq` gives the exact proportion $\#\Omega_K / \#\mathcal{W}^K = \prod_{k=1}^{K-1}(1 - k / 2^d)$ for $N = 1$ and $K \le 2^d$.
  - `Papers.arxiv_2204_03147.selfVisible_distinct_ratio_one` proves that the proportion equals $1$ when restricted to $K$-tuples of distinct vertices in $\{0, 1\}^d$.

### 5. Divisor vanishing threshold in Section 7 (Eq. (7.2))

- **Location**: Section 7, Eq. (7.2), `main.tex` line 1854.
- **Source statement**: *"Also, if $m \ge N$, the left side of (7.2) equals zero, since there are no pairs to count."*
- **Discrepancy**: At $m = N$ (for any $d \ge 1$ and $N \ge 1$), the distinct opposite corners $\mathbf{0} = (0, \dots, 0)$ and $(N, \dots, N)$ in $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$ have coordinate differences all equal to $-N$, so $m = N$ divides $\gcd(v_1 - w_1, \dots, v_d - w_d) = N$.
- **Counterexample**: `Papers.arxiv_2204_03147.exists_distinct_pair_dvd_self` in `Papers/arxiv_2204_03147/SelfVisibleProb.lean`.
- **Sharp repair**: `Papers.arxiv_2204_03147.not_exists_distinct_pair_dvd_of_gt` proves that no such distinct pair exists for $m > N$.

### 6. Self-visible $K$-polytopes at $N = 0$

- **Location**: Section 1, `main.tex` lines 471–472.
- **Source statement**: *"Let us note that if $N=0$ then $\mathcal{W}^K$ and $\Omega_K$ are reduced to a single point."*
- **Discrepancy**: When $N = 0$, $\mathcal{W} = \{\mathbf{0}\}$ and $\mathcal{W}^K = \{(\mathbf{0}, \dots, \mathbf{0})\}$ indeed has cardinality $1$. However, for any $K \ge 2$ (the standing assumption for self-visible $K$-polytopes in Section 1 and Section 7), the unique $K$-tuple $P \in \mathcal{W}^K$ has $P(0) = P(1) = \mathbf{0}$, and $\gcd(|0 - 0|, \dots, |0 - 0|) = 0 \ne 1$, so $\mathbf{0}$ is not visible from $\mathbf{0}$ and $\Omega_K = \emptyset$.
- **Formal theorems**: `Papers.arxiv_2204_03147.card_cubeFinset_zero` and `Papers.arxiv_2204_03147.selfVisiblePolytopes_zero_eq_empty` in `Papers/arxiv_2204_03147/SelfVisibleProb.lean`.
