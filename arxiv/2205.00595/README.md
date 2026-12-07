# Trisecting the 9-Vertex Complex Projective Plane (`arXiv:2205.00595v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Evan Schwartz, *"Trisecting the 9-vertex complex projective plane"* (`arXiv:2205.00595v4`).

## Overview

This package formalizes the complete topological and combinatorial construction of the paper:

- **Real case (§2):** the trisection $\mathbb{R}\mathbb{P}^2 = \beta_1 \cup \beta_2 \cup \beta_3$ into three squares, the $6$-vertex minimal triangulation $\mathbb{R}\mathbb{P}^2_6$, its $18$-triangle symmetry-breaking subdivision, and an $S$-to-$\Sigma$-equivariant homeomorphism $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathbb{R}\mathbb{P}^2$ respecting the trisection.
- **Smooth complex trisection (§3):** the trisection $\mathbb{C}\mathbb{P}^2 = \beta_1 \cup \beta_4 \cup \beta_7$ into three bi-disks, the $3$-sphere boundaries $\partial \beta_j$, the solid tori $\beta_{14} \simeq_t S^1 \times D^2$, the flat hexagonal central torus $\overline{H} \simeq_i \beta_{147}$, the symmetries $\Sigma$ and $\mathcal{T}$ (coordinatewise complex conjugation with fixed locus $\mathbb{R}\mathbb{P}^2$), fixed-point sets, and the contractible loop $\alpha_{14} \subset \beta_{14}$.
- **Kühnel's $\mathbb{C}\mathbb{P}^2_9$ and its subdivision (§4–§5):** the $36$-facet $9$-vertex triangulation $\mathbb{C}\mathbb{P}^2_9$ with symmetries $S = (147)(258)(369)$ and $T = (23)(56)(89)$, its $4$-step stellar subdivision into $78$ $4$-simplices, the cone trisection $\mathbb{C}\mathbb{P}^2_9 = B_1 \cup B_4 \cup B_7$, the $13$-tetrahedron solid torus $B_{14} = B_{14}' \cup B_{14}''$ (**Lemma 5.2**), and the $7$-vertex central torus $B_{147} \cong T^2_7$.
- **Flat isometry, extra symmetry, and explicit homeomorphism (§5–§7):** the $S$- and $T$-equivariant flat isometry $h_{147} : B_{147} \simeq_i \beta_{147}$, the $T$-fixed copy of $\mathbb{R}\mathbb{P}^2_6$, the explicit geodesic-bigon disk foliations of $Y_{14} \simeq_t \Upsilon_{14}$, the explicit $T$-equivariant gluing $h_{14} : B_{14} \simeq_t \beta_{14}$, and the coned global homeomorphism $h : |\mathbb{C}\mathbb{P}^2_9| \simeq_t \mathbb{C}\mathbb{P}^2$ proving **Theorem 5.1** together with the Section 6 vertex image table.

## Source & Attribution

- **Title**: *Trisecting the 9-vertex complex projective plane*
- **Author(s)**: Richard Evan Schwartz
- **Copyright**: Copyright © 2022 Richard Evan Schwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00595 (`arXiv:2205.00595v4`); arXiv math.AT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2205_00595.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv_2205_00595/RealCase.lean` — Section 2 smooth trisection of $\mathbb{R}\mathbb{P}^2$ and combinatorics of $\mathbb{R}\mathbb{P}^2_6$ and its $18$-triangle subdivision.
- `Papers/arxiv_2205_00595/RealSubdivision.lean` — Section 2 stellar subdivision homeomorphism and equivariant homeomorphism $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathbb{R}\mathbb{P}^2$.
- `Papers/arxiv_2205_00595/SmoothTrisection.lean` — Section 3 smooth trisection of $\mathbb{C}\mathbb{P}^2$, bi-disks, solid torus $\beta_{14}$, hexagonal flat torus $\overline{H} \simeq_i \beta_{147}$, symmetries $\Sigma$ and $\mathcal{T}$, and nullhomotopy of $\alpha_{14}$.
- `Papers/arxiv_2205_00595/ComplexCombinatorics.lean` — Section 4 definition of Kühnel's $\mathbb{C}\mathbb{P}^2_9$, symmetries $S, T$, simplex ranks, and the $78$-facet subdivision.
- `Papers/arxiv_2205_00595/ComplexSubdivision.lean` — Section 4–5 stellar subdivision homeomorphism $|\mathbb{C}\mathbb{P}^2_{9,\mathrm{sub}}| \simeq_t |\mathbb{C}\mathbb{P}^2_9|$, pieces $B_j$, intersections $B_{14}, B_{17}, B_{47}$, decomposition $B_{14} = B_{14}' \cup B_{14}''$, and $B_{147} \cong T^2_7$.
- `Papers/arxiv_2205_00595/SolidTorusPieces.lean` — Section 5 $3$-ball structures of $B_{14}'$ and $B_{14}''$ and their intersection along the two disjoint grey triangles $\{2,5,9\}$ and $\{3,6,8\}$.
- `Papers/arxiv_2205_00595/SolidTorus.lean` — Section 5 proof of **Lemma 5.2** ($B_{14}$ is a solid torus, `solidTorusHomeomorphB14`).
- `Papers/arxiv_2205_00595/SolidTorusBoundary.lean` — Section 5 identification of $\partial B_{14}$ with $B_{147}$ under `solidTorusHomeomorphB14`.
- `Papers/arxiv_2205_00595/FlatTorusMetric.lean` — Section 5–6 intrinsic equilateral flat simplicial metric on $B_{147}$ (edge length $\sqrt{6/7}$) via piecewise-simplicial chains, proved independently of $\overline{H}$.
- `Papers/arxiv_2205_00595/FlatTorusAffine.lean` — Section 5–6 lattice basis $(p_2, w_2)$, coherent affine lift $|T^2_7| \simeq_t \overline{H}$, and $h_{147} : B_{147} \simeq_t \beta_{147}$.
- `Papers/arxiv_2205_00595/FlatTorusIsometry.lean` — Section 5–6 proof that `b147FlatDist` matches `HexTorus` (`b147FlatDist_eq_dist_hexTorus`), yielding the flat isometry $h_{147} : B_{147} \simeq_i \beta_{147}$, equivariance under $S, T$, vertex/midpoint images, and loops $a_{14}, a_{14}'$.
- `Papers/arxiv_2205_00595/ExplicitDisks.lean` — Section 6 meridional disks $D_{14}', D_{14}'', \Delta_{14}', \Delta_{14}''$ and coning maps.
- `Papers/arxiv_2205_00595/ExplicitFoliation.lean` — Section 6–7 upper half solid torus $\Upsilon_{14}$, geodesic bigon foliation of $Y_{14}$, and core path $[14]$–$[259]$–$[[23][89]]$.
- `Papers/arxiv_2205_00595/ExplicitTorusGluing.lean` — Section 7 injectivity and homeomorphism `[0, 1] × D² ≃ₜ Y₁₄` (`y14FoliationHomeomorph`).
- `Papers/arxiv_2205_00595/ExplicitH14.lean` — Section 6–7 decomposition $B_{14} = Y_{14} \cup T(Y_{14})$, gluing $h_{Y_{14}} : Y_{14} \simeq_t \Upsilon_{14}$, and explicit $T$-equivariant homeomorphism $h_{14} : B_{14} \simeq_t \beta_{14}$.
- `Papers/arxiv_2205_00595/RealFixedSet.lean` — Section 6 homeomorphisms $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathrm{Fix}(T)$ and $|\mathbb{R}\mathbb{P}^2_{6,\mathrm{sub}}| \simeq_t \mathrm{Fix}(T_{\mathrm{sub}})$ and the three fixed edges in $B_{14}$.
- `Papers/arxiv_2205_00595/MainTheorem.lean` — Section 5–7 gluing $h_{14} \cup h_{17} \cup h_{47}$, radial coning to $h : |\mathbb{C}\mathbb{P}^2_9| \simeq_t \mathbb{C}\mathbb{P}^2$, **Theorem 5.1** (`main_theorem`), Section 6 vertex image table, $T$-fixed restriction, and formalization-note counterexamples.

## Claim-by-Claim Index

| Source Item (`CP2paper.tex`) | Formalized Declaration(s) |
|---|---|
| §2 Real trisection & $\mathbb{R}\mathbb{P}^2_6 \simeq_t \mathbb{R}\mathbb{P}^2$ (`lines 263–318`) | `RealCase.rp2SubdivHomeoRealProjective`, `RealCase.rp2SixHomeoRealProjective`, `RealCase.rp2SubdivHomeoRealProjective_image_rp2BSet`, `RealCase.rp2SixHomeoRealProjective_rp2RealS` |
| §3 Smooth trisection of $\mathbb{C}\mathbb{P}^2$, $\partial\beta_j \simeq_t S^3$, $\beta_{14} \simeq_t S^1 \times D^2$ (`lines 325–354`) | `ComplexProjectiveTrisection.betaBidiskHomeomorph`, `partialBetaHomeomorphSphereThree`, `solidTorusHomeomorphBeta14`, `torusHomeomorphBeta147` |
| §3 Hexagonal flat torus $\overline{H} \simeq_i \beta_{147}$, symmetries, $\alpha_{14}$ nullhomotopic (`lines 357–394`) | `ComplexProjectiveTrisection.hexTorusIsometryEquivBeta147`, `fixedPoints_sigmaComplex`, `fixedPointsTauComplexHomeomorph`, `range_ofRealProjectiveSpace_inter_beta147`, `alpha14_nullhomotopic` |
| §4–§5 $\mathbb{C}\mathbb{P}^2_9$, $78$-simplex subdivision, $B_{14}$ ($13$ tetrahedra), $B_{147} \cong T^2_7$ (`lines 396–513`) | `CP2Nine.cp2SubdivToOrig`, `CP2Nine.cp2NineSubdivFacets_card`, `CP2Nine.B14Facets_card`, `CP2Nine.disjoint_interior_cp2BSet`, `CP2Nine.torus7RealizationHomeomorphB147` |
| **Lemma 5.2** (`\label{lem}`, `lines 515–541`): $B_{14}$ is a solid torus | `SolidTorus.solidTorusHomeomorphB14`, `SolidTorus.nonempty_solidTorusHomeomorphB14`, `SolidTorus.solidTorusHomeomorphB14_boundary` |
| §5–§6 Flat isometry $h_{147} : B_{147} \simeq_i \beta_{147}$ (`lines 550–580`) | `FlatTorusIsometry.b147FlatDist`, `FlatTorusIsometry.b147FlatDist_eq_dist_hexTorus`, `FlatTorusIsometry.h147Isometry`, `FlatTorusIsometry.h147_subdivRealS`, `FlatTorusIsometry.h147_subdivRealT`, `FlatTorusIsometry.h147_a14Loop` |
| §6 Fixed set of $T$ is $\mathbb{R}\mathbb{P}^2_6$ (`lines 601–614`) | `RealFixedSet.rp2SixHomeomorphFixedPointsT`, `RealFixedSet.rp2SixSubdivHomeomorphFixedPointsT`, `RealFixedSet.fixedPointsT_inter_B14Set`, `hMainFixedReal`, `hMainFixedReal_rp2RealS` |
| §6–§7 Disks $D_{14}', D_{14}''$, half-balls $Y_{14}, \Upsilon_{14}$, explicit bigon foliation & $h_{14}$ (`lines 616–760`) | `ExplicitFoliation.diskD14PrimeHomeomorphDisk`, `diskD14DoublePrimeHomeomorphDisk`, `y14FoliationHomeomorph`, `upsilon14FoliationHomeomorph`, `Y14_union_subdivRealT`, `Y14_inter_subdivRealT`, `h14`, `h14_subdivRealT`, `h14_eq_h147` |
| **Theorem 5.1** (`\label{main}`, `lines 467–477`): Equivariant homeomorphism $h : \mathbb{C}\mathbb{P}^2_9 \to \mathbb{C}\mathbb{P}^2$ | `Papers.arxiv_2205_00595.hMain`, `Papers.arxiv_2205_00595.main_theorem` |
| §6 Vertex image table (`lines 684–699`) | `hSubdiv_vertex_one`, `hSubdiv_vertex_mid14`, `hSubdiv_vertex_center147`, `hSubdiv_mid56`, `hMain_vertex_two`, `hSubdiv_bary259`, `FlatTorusIsometry.two_smul_p2Hex_sub_sigmaHex_sq` |

## Formalization Notes

Two minor sign/coordinate conventions in `CP2paper.tex` (`arXiv:2205.00595v4`) are clarified and repaired cleanly with explicit counterexample theorems under standard Lean axioms:

1. **Direction of the cyclic shift $\Sigma$ (`CP2paper.tex:289`, `339–340`, `472–474`, `582–583`, `699`, `arXiv:2205.00595v4`):**
   At `CP2paper.tex:289`, $\Sigma$ is written literally as the leftward shift $\Sigma_{\mathrm{lit}} : (x_1, x_2, x_3) \mapsto (x_2, x_3, x_1)$, which maps $[1:0:0] \mapsto [0:0:1]$ (sending $\beta_1 \mapsto \beta_7 \mapsto \beta_4 \mapsto \beta_1$), whereas $S = (147)(258)(369)$ maps $1 \mapsto 4 \mapsto 7 \mapsto 1$ ($B_1 \mapsto B_4 \mapsto B_7 \mapsto B_1$). As verified in `Papers.arxiv_2205_00595.not_exists_equivariant_sigmaComplexLit`, no map $h : |\mathbb{C}\mathbb{P}^2_9| \to \mathbb{C}\mathbb{P}^2$ sending $1 \mapsto [1:0:0]$ and $4 \mapsto [0:1:0]$ can satisfy $h \circ S = \Sigma_{\mathrm{lit}} \circ h$. Everywhere else in the paper — including $h_{17} = \Sigma^{-1} \circ h_{14} \circ S$ (`CP2paper.tex:582`) and $2 p_2 - \Sigma^2(p_2) = (-1, 2, -1)$ for $p_2 = (-1, 5, -4)/7$ (`CP2paper.tex:699`) — the covariant rightward shift $\Sigma = \Sigma_{\mathrm{lit}}^{-1} : [z_1:z_4:z_7] \mapsto [z_7:z_1:z_4]$ (`ComplexProjectiveTrisection.sigmaComplex`, and `RealCase.sigmaReal` in the real case) is used. With this covariant $\Sigma$, all four conclusions of Theorem 5.1 (`Papers.arxiv_2205_00595.main_theorem`), the Section 2 real-case equivariance, and the lattice equation at line 699 (`FlatTorusIsometry.two_smul_p2Hex_sub_sigmaHex_sq`) hold verbatim.

2. **Basepoint selecting the upper half-solid-torus component $\Upsilon_{14}$ (`CP2paper.tex:641–643`, `arXiv:2205.00595v4`):**
   At `CP2paper.tex:641–643`, $\Upsilon_{14}$ is described as the component of $\beta_{14} \setminus (\Delta_{14}' \cup \Delta_{14}'')$ containing $[1:1:i]$. Because $\Delta_{14}'' = \{[1:1:z] \mid |z| \le 1\}$, the point $[1:1:i]$ lies on the boundary disk $\Delta_{14}''$ itself rather than in the complement (`Papers.arxiv_2205_00595.point_one_one_I_not_mem_beta14_diff`). The intended upper half-solid-torus is $\Upsilon_{14} = \{[1:u:z] \in \beta_{14} \mid \mathrm{Im}(u) \ge 0\}$ (with interior component containing $[1:i:0]$ and $[1:e^{4\pi i/7}:0]$, as proved in `Papers.arxiv_2205_00595.point_I_zero_mem_beta14_diff` and `ExplicitFoliation.point_exp4pi7_zero_mem_upsilon14`), matching the coordinate description $\Upsilon_{14} = [0, \pi] \times D^2$ under $[1:u:z] \mapsto (\arg u, z)$ at `CP2paper.tex:742–744`.
