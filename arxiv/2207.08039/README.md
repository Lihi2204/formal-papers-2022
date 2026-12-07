# Further Study on Domains and Quasihyperbolic Distances (`arXiv:2207.08039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, examples, lemmas, theorems,
and corollaries of `arXiv:2207.08039v1`.

## Formalization Notes

All items below refer to the staged source `arXiv:2207.08039v1`
(`domains.tex`, submitted 2022-07-16). None of these points affect
the main geometric conclusions of the paper: Items 1, 2, and 4 are amended statement issues
accompanied by self-contained Lean counterexample witnesses proved under standard Lean axioms,
whereas Item 3 is a proof-body adjustment (Theorem  holds literally).

### 1. Section 3.2, First Theorem (`domains.tex`, lines 146–152; display at lines 149–150) — Displayed Integrand `k(z, z_0; Ω_T)` vs. `k(z, z_0; Ω)`

- **Source text**: For an essential tube $T$ of a domain $\Omega \subseteq \mathbb{R}^n$ with
  connected component $\Omega_T \subseteq T \cap \Omega$ and basepoint
  $z_0 \in \Omega \setminus \Omega_T$, the displayed lower bound writes
  $\int_{\Omega_T} k(z, z_0; \Omega_T)^s\, dz \geq C(s,n) c r^{n} \left(\frac{l}{r}\right)^{s+1}$.
- **Mathematical issue**: Because $z_0 \notin \Omega_T$, no curve contained in $\Omega_T$ can join
  any $z \in \Omega_T$ to $z_0$. In the proof (`domains.tex`, lines 154–176, notably line 169) and
  in Corollary  (`domains.tex`, lines 182–183), the authors bound paths in
  $\Omega$ and integrate $k(z, z_0; \Omega)^s$ over $\Omega_T$.
- **Formalization & Lean witness**:
  - `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`
    (`EssentialTubesCore.lean`) proves the intended lower bound for `Metric.quasihyperbolicDist Ω z z₀`.
  - `Papers.arxiv_2207_08039.quasihyperbolicEDist_eq_top_of_notMem_right`,
    `Papers.arxiv_2207_08039.quasihyperbolicDist_eq_zero_of_notMem_right`, and
    `Papers.arxiv_2207_08039.exists_essentialTube_quasihyperbolicEDist_eq_top`
    (`EssentialTubes.lean`) show that for $z_0 \notin \Omega_T$, the `[0, ∞]`-valued distance
    `Metric.quasihyperbolicEDist ΩT z z₀` equals `⊤` on all of $\Omega_T$, while under `.toReal`
    totalization the literal integral over $\Omega_T$ equals `0`.

### 2. Section 4, Lemma  (`domains.tex`, lines 355–361) — Measure-Zero Base Piece `S_0`

- **Source text**: Given a generalized Whitney subdivision $\mathcal{S}$ of $\Omega$ and a piece
  $S_0 \in \mathcal{S}$ with $z_0 \in S_0$, let $L_j$ denote the union of those sets in
  $\mathcal{S}$ that are $j$ sets away from $S_0$. Lemma  states
  $\int_{\Omega} [k(z,z_0; \Omega)]^s\, dz \leq (2M)^s \sum_{j=0}^{\infty}(j+1)^s |L_{j}|$.
- **Mathematical issue**: The valid-subdivision chain axiom (`domains.tex`, line 304) requires that
  for every $z_0, z \in \bigcup_{S \in \mathcal{S}} S$ there exist a frontier-adjacent chain starting
  at *some* set in $\mathcal{S}$ containing $z_0$, not necessarily the chosen set $S_0$. If $S_0$ has
  Lebesgue measure zero and lies strictly inside the interior of another piece of $\mathcal{S}$ (for
  example, adjoining $S_0 = \{z_0\}$ to the triadic Whitney subdivision of $(0, 1)^2$), all axioms
  of a generalized Whitney subdivision remain satisfied, yet $L_0 = \{z_0\}$ and $L_j = \emptyset$
  for all $j \ge 1$, so the right-hand side vanishes while the left-hand side is strictly positive.
- **Formalization & Lean witness**:
  - `Papers.arxiv_2207_08039.exists_counterexample_kestlemma_of_measure_zero`
    (`WhitneyErrata.lean`) proves this counterexample on $(0, 1)^2$.
  - `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_le_of_whitney` and
    `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_le_of_whitney_of_unique`
    (`WhitneySubdivision.lean`) establish the layer-sum estimate under `0 < volume S₀` or
    uniqueness of $S_0 \ni z_0$ (both of which hold in every application in Sections 4–6).

### 3. Section 5, Proof of Theorem  (`domains.tex`, lines 478–490) — Disjoint Tube Indexing and Slice Exponent

- **Source text**: In the necessity proof for $\alpha > 1$, the source places tubes over consecutive
  dyadic intervals $[a_j, a_{j-1}] = [2^{-j}, 2^{-(j-1)}]$ ($j \ge 3$, line 481) and writes
  $c = (a/b)^{\alpha n}$ (line 479) for the cross-sectional slice volume constant.
- **Mathematical issue**: Consecutive intervals $[2^{-j}, 2^{-(j-1)}]$ share endpoints at
  $x_1 = 2^{-j}$, so the corresponding closed-end subsets $\Omega_{T_j}$ overlap on boundary
  cross-sections rather than being strictly disjoint; moreover, since the cusp radius at $x_1 = a$
  is $a^\alpha$ while the tube radius is $r = b^\alpha$, the $(n - 1)$-dimensional cross-sectional
  volume ratio is $(a^\alpha / b^\alpha)^{n-1} = (a/b)^{\alpha(n-1)}$ rather than $(a/b)^{\alpha n}$.
- **Formalization**: `Papers.arxiv_2207_08039.not_isLsAveraging_cuspDomain_of_ge`
  (`CuspDomainsBasic.lean`) uses pairwise-disjoint even-indexed intervals
  $[2^{-(2k+4)}, 2^{-(2k+3)}]$ with constant $c = (1/2)^{\alpha(n-1)}$. Because $c$ is still a
  strictly positive constant independent of $k$, the series diverges under the exact condition
  $(\alpha - 1)(s - n + 1) \ge n$ stated in Theorem .

### 4. Section 7, Corollary  and Mixed-Exponent Union Theorem (`domains.tex`, lines 1005 and 1011) — Lower Bound `1 ≤ t` on Averaging Exponents

- **Source text**: Section 2 (`domains.tex`, line 75) defines $L^s(\mu)$-averaging domains only for
  $1 \le s < \infty$. In Section 7, Corollary  (`domains.tex`, line 1005) states
  that if $G$ is $L^s(\mu)$-averaging and $0 < t < s$, then $G$ is $L^t(\mu)$-averaging; the final
  theorem (`domains.tex`, line 1011) similarly writes $s_i > 0$.
- **Mathematical issue**: While Hölder's inequality for normalized quasihyperbolic $L^t(\mu)$ vs.
  $L^s(\mu)$ averages holds for all $0 < t < s$, the definition of an
  $L^t(\mu)$-averaging domain requires $1 \le t$. When $0 < t < 1$, no domain satisfies the
  Section 2 definition. In the final mixed-exponent union theorem, each hypothesis that $G_i$ is
  $L^{s_i}(\mu)$-averaging already implies $1 \le s_i$, so $\min_i s_i \ge 1$ automatically holds.
- **Formalization & Lean witness**:
  - `Papers.arxiv_2207_08039.setLAverage_rpow_quasihyperbolicDist_mono` (`UnionDomains.lean`)
    proves inequality  for all $0 < t < s$.
  - `Papers.arxiv_2207_08039.isLsAveraging_of_lt_exponent` (`UnionDomains.lean`) proves Corollary
     for $1 \le t < s$ on any second-countable pseudometric measure space without
    $A_r$ or domain-geometry assumptions (via `MeasureTheory.IsLsAveraging.mono_exponent`).
  - `Papers.arxiv_2207_08039.not_isLsAveraging_unitBall_half` and
    `Papers.arxiv_2207_08039.exists_counterexample_ltlscor_unitBall` (`UnionDomains.lean`) prove
    that the unit ball in $\mathbb{R}^2$ with $w \equiv 1 \in A_2$ is $L^2$-averaging yet not
    $L^{1/2}$-averaging.
  - `Papers.arxiv_2207_08039.isLsAveraging_finset_biUnion_min` and
    `Papers.arxiv_2207_08039.isLsAveraging_fin_iUnion_min` (`UnionDomains.lean`) prove the
    mixed-exponent connected union theorem under the domain-local $A_r(\bigcup_i G_i)$ condition
    without any extra lower-bound hypothesis beyond `IsLsAveraging` on each $G_i$.

## Source & Attribution

- **Title**: *Further Study on Domains and Quasihyperbolic Distances*
- **Author(s)**: Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae
- **Copyright**: Copyright © 2022 Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08039 (`arXiv:2207.08039v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Staged from `arXiv:2207.08039v1` (`domains.tex`, submitted 2022-07-16).
- **Namespace isolation**: All paper-specific declarations reside in
  `namespace Papers.arxiv_2207_08039` and are exported via `Papers/arxiv_2207_08039.lean`.
- **Shared mathematical carriers**:
  - Weighted and unweighted $L^s(\mu)$-averaging domains: `MeasureTheory.IsLsAveraging`
    (`PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.{Basic,Sufficiency,ConnectedUnions,ConvexDomains}`).
  - Quasihyperbolic distance and length: `Metric.quasihyperbolicDist`, `Metric.quasihyperbolicEDist`,
    `Metric.quasihyperbolicLength`
    (`PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace`).
  - John domains: `Metric.IsJohnDomain`, `Metric.IsJohnDomainWithCenter`
    (`PaperLib.Analysis.GromovHyperbolicDomains.UniformDomains`).
  - $p$-Poincaré domains and star-convex Poincaré–Wirtinger inequalities:
    `MeasureTheory.IsPoincareDomain`, `MeasureTheory.isPoincareDomain_of_starConvex`
    (`PaperLib.Analysis.Sobolev.StarShapedPoincare`).
  - Muckenhoupt $A_r$ weights: `MeasureTheory.IsMuckenhouptWeight`
    (`PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.{Basic,SelfImprovement}`) and
    domain-restricted weights `MeasureTheory.IsMuckenhouptWeightOn`
    (`PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.ConnectedUnions`, requiring
    $1 < r$). In Section 7 (`UnionDomains.lean`), Lemma  and the
    quasihyperbolic-chain union, exponent, and mixed-exponent theorems
    (`*_of_isMuckenhouptWeight`) use the ambient Haar $A_r(\mu)$ condition ($1 < r$), while the
    direct measure-level connected union theorems use the exact domain-restricted $A_r(\bigcup G_i)$
    condition `IsMuckenhouptWeightOn` (with subset restriction `isMuckenhouptWeightOn_mono`), and
    Corollary  holds for general finite-measure sets on second-countable
    pseudometric spaces when $1 \le t < s$.
- **Formalization notes & minor repairs**: Four localized source discrepancies (Items 1, 2, and 4 with formal
  Lean counterexample witnesses; Item 3 a proof-body note) are documented in `## Formalization Notes`.

## Module & Theorem Guide

| Module | Paper Section | Principal Formalized Results |
|:--- |:--- |:--- |
| `Basic.lean` | Sec. 2 | Isometric/Haar coordinate splitting (`splitFirstLIE`, `splitFirstEquiv`), rigid-motion invariance (`isLsAveraging_affine_isometry`), coordinate boxes (`openBox`, `closedBox`), quasihyperbolic segment/chain bounds (`quasihyperbolicDist_segment_le`, `quasihyperbolicDist_chain_le`). |
| `EssentialTubesCore.lean` | Sec. 3.1–3.2 | Oriented Euclidean tubes (`Tube`), essential tubes (`IsEssentialTube`), boundary-distance bound (`boundaryDist_le_of_mem_essentialTube`), $L^s$ quasihyperbolic tube lower bound (`lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`), divergence criteria (`not_isLsAveraging_of_essentialTubes`, `not_isLsAveraging_of_essentialTubeSum_eq_top`). |
| `RoomsAndHalls.lean` | Sec. 3.3 (Ex. 1) | Planar rooms-and-halls domain `roomsAndHalls`, topological properties, failure of $p$-Poincaré (`not_isPoincareDomain_roomsAndHalls`) for $1 \le p < \infty$ and $L^s$-averaging (`not_isLsAveraging_roomsAndHalls`) for $1 \le s$. |
| `DiskAndRooms.lean` | Sec. 3.3 (Ex. 2) | Planar star-shaped disk-and-rooms domain `diskAndRooms`, star-convexity (`starConvex_diskAndRooms`), $p$-Poincaré property (`isPoincareDomain_diskAndRooms`) for $1 \le p < \infty$, failure of $L^s$-averaging (`not_isLsAveraging_diskAndRooms`) for $1 \le s$. |
| `EssentialTubes.lean` | Sec. 3 | Section 3 combined exports and formal witnesses (`quasihyperbolicEDist_eq_top_of_notMem_right`, `exists_essentialTube_quasihyperbolicEDist_eq_top`) for the Section 3.2 integrand notation slip. |
| `WhitneySubdivision.lean` | Sec. 4 | Valid subdivisions (`IsValidSubdivision`), quasihyperbolic chain upper bound (`quasihyperbolicDist_le_sum_of_validSubdivision`), generalized Whitney subdivisions and layers (`IsGeneralizedWhitneySubdivision`, `SubdivisionLayer`), layer-sum $L^s$ integral bounds (`lintegral_quasihyperbolicDist_rpow_le_of_whitney`, `lintegral_quasihyperbolicDist_rpow_le_of_whitney_of_unique`). |
| `UnitCubeWhitney.lean` | Sec. 4 | Explicit triadic generalized Whitney subdivision of $(0, 1)^n$ (`unitCubeSubdivision`, `isGeneralizedWhitneySubdivision_unitCube`), layer measure bound (`volume_subdivisionLayer_unitCube_le`), $L^s$-averaging property (`isLsAveraging_unitCube`). |
| `WhitneyErrata.lean` | Sec. 4 | Measure-zero base-piece counterexample (`exists_counterexample_kestlemma_of_measure_zero`) showing necessity of $0 < \mathrm{volume}(S_0)$ or uniqueness at $z_0$ in the Section 4 layer-sum bound. |
| `CuspDomainsBasic.lean` | Sec. 5 | Cusp domains `cuspDomain n α`, star-convexity and $p$-Poincaré property for $\alpha \ge 0$ (`isPoincareDomain_cuspDomain`), convexity/John/$L^s$-averaging for $0 \le \alpha \le 1$ (`isLsAveraging_cuspDomain_of_le_one`), necessity for $\alpha > 1$ (`not_isLsAveraging_cuspDomain_of_ge`), planar finite John intersection (`cuspDomain_fin_two_eq_iInter_john`). |
| `CuspDomainsWhitney.lean` | Sec. 5 | Subdivision cells `cuspCell`, diameter/boundary-distance/quasihyperbolic/volume lemmas, cap John domain `cuspCap` (`isJohnDomain_cuspCap`), sufficiency (`isLsAveraging_cuspDomain_of_lt`), and full iff characterization `isLsAveraging_cuspDomain_iff`: $\Omega_\alpha$ is $L^s$-averaging iff $(\alpha - 1)(s - n + 1) < n$. |
| `BlockDomainsDefs.lean` | Sec. 6 | Triadic block tower geometry (`blockLevel`, `blockSide`, `blockHeight`, `blockCube`, `blockConnector`, `blockDomain`), openness, boundedness, connectedness, and measure-zero boundary interface (`volume_blockDomain_sdiff_interior_eq_zero`). |
| `BlockDomains.lean` | Sec. 6 | Consecutive block-center chain (`quasihyperbolicDist_blockCenter_succ_le`), similarity pullback sufficiency (`isLsAveraging_blockDomain`), essential-tube necessity (`blockTube_isEssentialTube`, `not_isLsAveraging_blockDomain`), and exact threshold `isLsAveraging_blockDomain_iff`: `blockDomain n` is $L^s$-averaging iff $s < n \log_2 3 - 1$. |
| `UnionDomains.lean` | Sec. 7 | Domain-local $A_r(\Omega)$ restriction (`isMuckenhouptWeightOn_mono`), weighted characterization (`isLsAveraging_iff_setLAverage_quasihyperbolicDist_le`), subset monotonicity (`quasihyperbolicDist_subset_le`), binary and finite connected union closure under ambient $A_r(\mu)$ (`isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight`, `isLsAveraging_finset_biUnion_of_isMuckenhouptWeight`, `isLsAveraging_fin_iUnion_of_isMuckenhouptWeight`) and `IsMuckenhouptWeightOn` (`isLsAveraging_union_of_nonempty_inter`, `isLsAveraging_finset_biUnion`, `isLsAveraging_fin_iUnion`), exponent monotonicity (`setLAverage_rpow_quasihyperbolicDist_mono`, `isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight`, `isLsAveraging_of_lt_exponent`), mixed-exponent union closure (`isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight`, `isLsAveraging_fin_iUnion_min_of_isMuckenhouptWeight`, `isLsAveraging_finset_biUnion_min`, `isLsAveraging_fin_iUnion_min`), and $0 < t < 1$ counterexample (`exists_counterexample_ltlscor_unitBall`). |
