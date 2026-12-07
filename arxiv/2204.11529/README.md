# Filling Space with Hypercubes of Two Sizes — The Pythagorean Tiling in Higher Dimensions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jakob Führer, *"Filling space with hypercubes of two sizes -- The pythagorean tiling in higher dimensions"* (`arXiv:2204.11529v2`, DOI `10.1112/mtk.12152`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the allowlisted Minkowski–Hajós theorem (`PaperLib.EuclideanGeometry.minkowski_hajos` in `PaperLib.Geometry.Convex.HypercubeTiling.MinkowskiHajos`; G. Hajós, *Mathematische Zeitschrift* 47 (1942), 427–467, Satz 9).

## Axioms

All results in Sections 2–3 and all two-size local/global uniqueness results in Section 4 (`lemma7_nu_cycle`, `erratum_lemma7_cycle_length_ne_n`, `uniqueness_two_size_lattice_tiling`, `remark1_bolcskei_existence`) rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Single-size exclusion at the start of Section 4 (`exists_both_sizes_of_unilateral_lattice_tiling`, `theorem1_main`, and `remark1_bolcskei_uniqueness_implication`) additionally invokes the `PaperLib` `@[megatheorem]` declaration `PaperLib.EuclideanGeometry.minkowski_hajos` (`PaperLib/Geometry/Convex/HypercubeTiling/MinkowskiHajos.lean`), formalizing the Minkowski–Hajós theorem (H. Minkowski 1907; G. Hajós, *Mathematische Zeitschrift* 47 (1942), 427–467, Satz 9).

## Formalization Notes

1. **Cycle length in Section 4, Lemma 7 (`paper.tex`, lines 1185–1200, `arXiv:2204.11529v2`)**
   - **Statement in source**: Section 4, Lemma 7 (`paper.tex:1185–1187`) states *"$G$ is a cycle of length $n$ and $\nu^n(T_i^\pm) = T_i^\mp$"*, and the final line of its proof (`paper.tex:1200`) deduces $k/2 = n$ for a cycle $C = (\bar{T}_1, \dots, \bar{T}_k)$ with $\bar{T}_{k/2 + 1} = T_1^+$.
   - **Note**: Because the vertex set $V = \mathcal{T} = \{T_1^-, \dots, T_n^-, T_1^+, \dots, T_n^+\}$ has $2n$ vertices and $\nu^n(T_i^-) = T_i^+ \neq T_i^-$, the directed functional graph $G$ is a single directed cycle of length $2n$ rather than $n$; indeed $k/2 = n$ in the proof gives $k = 2n$. (Figure 4 at `paper.tex:1170–1173` likewise illustrates a 4-cycle $T_2^- \to T_1^- \to T_2^+ \to T_1^+ \to T_2^-$ in dimension $n = 2$.)
   - **Lean counterexample & corrected formalization**: `Papers.arxiv_2204_11529.erratum_lemma7_cycle_length_ne_n` (`Papers/arxiv_2204_11529/UniquenessGlobal.lean`) verifies on the unilateral two-size lattice tiling `standardPythagoreanTiling 2 1 2` ($n = 2$, $p = 1$, $q = 2$) that for every vertex $u \in \mathrm{Fin}\,2 \times \mathrm{Bool}$, `nuStep^[2] u ≠ u` and `nuStep^[4] u = u` (with no $0 < k < 4$ fixing $u$). The general corrected $2n$-cycle theorem is proved in `Papers.arxiv_2204_11529.lemma7_nu_cycle`.

## Source & Attribution

- **Title**: *Filling space with hypercubes of two sizes -- The pythagorean tiling in higher dimensions*
- **Author(s)**: Jakob Führer
- **Copyright**: Copyright © 2022 Jakob Führer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11529v2 (`arXiv:2204.11529v2`); DOI: `10.1112/mtk.12152`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All definitions, lemmas, propositions, theorems, and remarks of `arXiv:2204.11529v2` are formalized in Lean 4 on canonical Euclidean hypercube tiling, signed-permutation symmetry group $B'_n$, and matrix lattice fundamental-domain carriers (`PaperLib/Geometry/HypercubeTiling/Basic.lean`):

- **Formalized results**:
  - **Shared constructions** (`Defs.lean`): negacyclic shift matrix, Pythagorean lattice matrix $A$, fundamental domain $C$, and standard Pythagorean tiling.
  - **Section 1** (`PaperLib/Geometry/HypercubeTiling/Basic.lean`, `UniquenessGlobal.lean`): Conjecture 1 (Bölcskei's equitransitive uniqueness conjecture), Theorem 1 (`theorem1_main`), and Remark 1 (`remark1_bolcskei_existence`, `remark1_bolcskei_uniqueness_implication`).
  - **Section 2** (`Existence.lean`): Claims 1–4, Lemma 1, Remark 3, Lemma 2, and Theorem 2 (`theorem2_existence`).
  - **Section 3** (`Symmetry.lean`, `Periodicity.lean`): Theorem 3 on the stabilizer in $B'_n$ of cardinality $2n$, Theorem 4 on minimal axis period $p^n + q^n$ and unilateral tiling of $(\mathbb{Z}/(p^n+q^n)\mathbb{Z})^n$, and Remark 4 on the $p=1, q=2$ packing bound.
  - **Section 4** (`UniquenessLocal.lean`, `UniquenessNeighbour.lean`, `UniquenessGlobal.lean`): Lemmas 3–6, Lemma 7 with exact cycle length $2n$ alongside the $n = 2$ counterexample `erratum_lemma7_cycle_length_ne_n` (see `## Formalization Notes`), fundamental-domain determinant $|B| = p^n + q^n$, two-size lattice tiling uniqueness, and single-size exclusion `exists_both_sizes_of_unilateral_lattice_tiling`.
- **Conditional open-conjecture hypothesis in Section 1, Remark 1**: `remark1_bolcskei_uniqueness_implication` takes `EuclideanGeometry.BolcskeiConjectureAt n` as an explicit hypothesis to formalize Section 1, Remark 1's implication from Conjecture 1 (Bölcskei's equitransitive uniqueness conjecture) to unilateral lattice tiling uniqueness.
- **Side-length parameter convention**: Following the source paper, Section 1, Theorem 1 (`theorem1_main`), Section 2, Theorem 2 (`theorem2_existence`), and Section 1, Remark 1 (`remark1_bolcskei_existence`, `remark1_bolcskei_uniqueness_implication`) state $0 < q < p$, whereas Sections 2–4 (`Defs.lean` through `uniqueness_two_size_lattice_tiling`) work with $0 < p < q$ ($p$ small cube, $q$ big cube), bridged explicitly via `uniqueness_two_size_lattice_tiling_of_lt`.

## Module Map

| Source section / item | Lean module | Key declarations |
|---|---|---|
| Canonical hypercube tilings & Section 1, Conjecture 1 (Bölcskei conjecture) | `PaperLib/Geometry/HypercubeTiling/Basic.lean` | `IsHypercubeTiling`, `IsUnilateralHypercubeTiling`, `IsLatticeHypercubeTiling`, `IsSignedPermMatrix`, `BolcskeiConjectureAt`, `BolcskeiConjecture` |
| Minkowski–Hajós theorem & single-size exclusion (Hajós 1942, Section 4) | `PaperLib/Geometry/Convex/HypercubeTiling/MinkowskiHajos.lean` | `minkowski_hajos`, `not_isUnilateralHypercubeTiling_of_single_size_lattice`, `exists_two_sizes_of_unilateral_lattice_tiling`, `minkowski_hajos_dim_one` |
| Shared constructions (`A`, `C`) | `Papers/arxiv_2204_11529/Defs.lean` | `negacyclicShift`, `pythagoreanMatrix`, `pythagoreanDomain`, `standardPythagoreanTiling` |
| Section 2: Claims 1–4, Lemma 1, Remark 3, Lemma 2, Theorem 2 | `Papers/arxiv_2204_11529/Existence.lean` | `pythagoreanMatrix_det`, `claim1_reduce_strip`, `claim2_reduce_above`, `claim3_reduce_below`, `lemma1_isAddFundamentalDomain`, `lemma2_scaled_basis_not_mem_lattice`, `theorem2_existence` |
| Section 3: Theorem 3 (stabilizer in $B'_n$) | `Papers/arxiv_2204_11529/Symmetry.lean` | `IsNegacyclicToeplitz`, `theorem3_lattice_stabilizer_iff`, `card_pythagoreanStabilizer` |
| Section 3: Theorem 4 (periodicity & torus tiling) & Remark 4 ($p=1, q=2$ packing) | `Papers/arxiv_2204_11529/Periodicity.lean` | `theorem4_min_axis_period`, `theorem4_torus_tiling`, `card_pythagoreanTorusLattice`, `remark_packing_p1_q2` |
| Section 4 (Part 1): Lemmas 3–5, facet enumeration, point reflection | `Papers/arxiv_2204_11529/UniquenessLocal.lean` | `lemma3_small_cubes_disjoint`, `lemma4_small_big_shareCorner`, `existsUnique_bigCube_touching_small_facet`, `lemma5_opposite_big_cube`, `pointReflection_mem_tiling` |
| Section 4 (Part 2): Complementarity, Lemma 6, `ν`-neighbour relation | `Papers/arxiv_2204_11529/UniquenessNeighbour.lean` | `complementarity_of_bigCubes_touching_small`, `lemma6_unique_neighbour`, `IsNuNeighbour`, `existsUnique_nu_neighbour` |
| Section 4 (Part 3): Graph $G$, Lemma 7 (corrected), lattice equivalence; Section 1: Theorem 1, Remark 1 | `Papers/arxiv_2204_11529/UniquenessGlobal.lean` | `nuStep`, `lemma7_nu_cycle`, `erratum_lemma7_cycle_length_ne_n`, `uniqueness_two_size_lattice_tiling`, `exists_both_sizes_of_unilateral_lattice_tiling`, `theorem1_main`, `remark1_bolcskei_existence`, `remark1_bolcskei_uniqueness_implication` |
