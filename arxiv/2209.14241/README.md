# Cross Ratio Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Orgest Zaka, James F. Peters
- **Preprint**: `arXiv:2209.14241v1` (`math.GM`) — <https://arxiv.org/abs/2209.14241>
- **DOI**: <https://doi.org/10.5269/bspm.75627>
- **Journal**: *Boletim da Sociedade Paranaense de Matematica* (2025)
- **Compiled TeX Source**: `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`

## Source & Attribution

- **Title**: *Cross Ratio Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field*
- **Author(s)**: Orgest Zaka, James F. Peters
- **Copyright**: Copyright © 2022 Orgest Zaka, James F. Peters (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2209.14241> (`arXiv:2209.14241v1`); DOI: <https://doi.org/10.5269/bspm.75627>; Boletim da Sociedade Paranaense de Matematica 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`, including formal counterexamples and repaired statements documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, examples, remarks, propositions, theorems, and corollaries in `arXiv:2209.14241v1`, proving all sound statements alongside counterexamples and sharp repaired versions for eight minor source discrepancies (see `## Formalization Notes`):

1. **Synthetic Affine, Desarguesian, and Pappian Planes (`Section 1.1–1.2`)**:
   - Models affine, Desarguesian, and Pappian planes via canonical `Configuration.AffinePlane`, `Configuration.IsDesarguesConfig`, `Configuration.IsDesarguesian`, and `Configuration.IsPappian` (`PaperLib.Combinatorics.Configuration.DesarguesPlane`), and constructs synthetic addition and multiplication on any line $\ell^{OI}$ via parallel projections (`Figure 2`).
   - Proves independence of the auxiliary point $B_1 \notin \ell^{OI}$ directly from Desargues' axiom and equips `LinePoint P l` with a full `DivisionRing` structure in any Desarguesian affine plane and a `Field` structure in any Pappian Desarguesian affine plane under standard Lean axioms.
   - Uses canonical coordinate planes `(D × D, Configuration.LeftAffineLine D)` over division rings `D` and `(K × K, Configuration.AffinePlaneLine K)` over fields `K` (`PaperLib.Combinatorics.Configuration.LeftAffinePlane`), proves the Euclidean `Example 1` parallel and concurrent Desargues configurations on $\mathbb{R} \times \mathbb{R}$ (`euclidPlane_example1_parallel`, `euclidPlane_example1_concurrent`), and establishes `RingEquiv` identifications with the horizontal coordinate axes (`divCoordLineRingEquiv`, `coordLineRingEquiv`).
2. **Skew-Field Substructures and Two-/Three-Point Ratios (`Section 1.3–1.4`)**:
   - Formalizes the center $z[K]$ (`Subfield.center K`), centralizer $z_K(p)$ (`Subfield.centralizer {p}`), noncommutativity of `Subfield.centralizer {1}` over $\mathbb{H}[\mathbb{Q}]$ (`exists_not_comm_centralizer_quaternionRat`), conjugacy classes $[p_K]$, 2-point ratios $r(A : B) = B^{-1} A$ (`Figure 3`), and 3-point ratios $r(A, B; C) = (B - C)^{-1}(A - C)$ (`Figure 4`), including their bijectivity and sub-skew-field structures $\mathcal{R}_2$ and $\mathcal{R}_3$.
3. **Affine and Projective Cross Ratios (`Section 2`)**:
   - Formalizes the noncommutative cross ratio $c_r(A, B; C, D) = [(A - D)^{-1}(B - D)][(B - C)^{-1}(A - C)]$, its extension to `OnePoint K` ($\ell^{OI} \cup \{\infty\}$) including the commutation criterion for $c_r(\infty, B; C, D) = r^{-1}(C, D; B)$ (`projCrossRatio_infty_first_eq_inv_threePointRatio_iff`), the alternative orderings in Remark 1 (with non-equality witnesses over $\mathbb{H}[\mathbb{Q}]$ and equality in Pappian planes), degenerate-point identities, projective uniqueness and bijectivity, permutation identities ($I - c_r$, $c_r^{-1}$, and all six cross-ratio symmetries), inversion conjugation $c_r(A^{-1}, B^{-1}; C^{-1}, D^{-1}) = A \cdot c_r(A, B; C, D) \cdot A^{-1}$, and center/centralizer commutation criteria.
4. **Counterexamples and Sharp Repairs (`ErrataCounterexamples.lean`)**:
   - Eight minor typographical or statement discrepancies in `arXiv:2209.14241v1` are documented with compiling counterexamples on genuine carriers ($\mathbb{Q}$, $\mathbb{H}[\mathbb{Q}]$, $(\mathbb{Q} \times \mathbb{Q}, \mathrm{AffinePlaneLine}\ \mathbb{Q})$, and $(\mathbb{H}[\mathbb{Q}] \times \mathbb{H}[\mathbb{Q}], \mathrm{LeftAffineLine}\ \mathbb{H}[\mathbb{Q}])$) and proved in their exact repaired forms.

## Formalization Notes

Eight minor typographical or statement discrepancies in `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex` (`arXiv:2209.14241v1`) are documented with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2209_14241/ErrataCounterexamples.lean) and proved in their exact repaired forms; every sound theorem and sharp repaired statement in the paper is proved in full under standard Lean axioms.

1. **Section 1.4, Two-Point Ratio Multiplication Formula (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:306`)**:
   - Compiled statement writes $r(A : B \cdot C) = C^{-1} r(A : C)$ instead of $C^{-1} r(A : B)$.
   - Counterexample: `Papers.arxiv_2209_14241.erratum1_twoPointRatio_mul_right_counterexample` ($A = 1, B = 2, C = 3$ gives $1/6 \neq 1/9$).
   - Sharp repair: `Papers.arxiv_2209_14241.twoPointRatio_mul_right` and `Papers.arxiv_2209_14241.line_twoPointRatio_mul_right` ($r(A : B \cdot C) = C^{-1} r(A : B)$).
2. **Section 1.4, Two-Point Ratio Symmetry Equivalence (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:318`)**:
   - Compiled statement writes $r(A : B) = r(B : A) \iff A = B$ for $B \neq O$, omitting the solution $A = -B$ when $\mathrm{char}(K) \neq 2$.
   - Counterexample: `Papers.arxiv_2209_14241.erratum2_twoPointRatio_swap_counterexample` ($A = 1, B = -1$).
   - Sharp repair: `Papers.arxiv_2209_14241.twoPointRatio_eq_swap_iff` and `Papers.arxiv_2209_14241.line_twoPointRatio_eq_swap_iff` ($A = B \lor A = -B$ for nonzero $A, B$).
3. **Section 2, Theorem 1 — Omitted Point at Infinity (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:592-594`, `arXiv:2209.14241v1`)**:
   - Compiled statement omits the condition $R \neq r(A, B; C)$ (whose unique projective solution is $D = \infty$).
   - Counterexample: `Papers.arxiv_2209_14241.erratum3_theorem1_affine_omission_counterexample` ($A = 0, B = 1, C = 2$ and $R = r(0, 1; 2) = 2 \notin \{0, 1\}$ has no affine solution $D \in \ell^{OI}$, realizing $D = \infty$ in `OnePoint`).
   - Sharp repairs: `Papers.arxiv_2209_14241.existsUnique_crossRatio_eq`, `Papers.arxiv_2209_14241.existsUnique_projCrossRatio_eq`, `Papers.arxiv_2209_14241.line_existsUnique_crossRatio_eq`, and `Papers.arxiv_2209_14241.line_existsUnique_projCrossRatio_eq`.
4. **Section 2, Theorem 2 — Sign-Negation Identity (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:638`, `arXiv:2209.14241v1`)**:
   - Compiled statement writes $c_r(-A, -B; -C, -D) = c_r(A, B; D, C)$ (having swapped $C$ and $D$ at line 647 of the proof) instead of $c_r(A, B; C, D)$.
   - Counterexample: `Papers.arxiv_2209_14241.erratum4_theorem2_neg_counterexample` ($c_r(-0, -1; -2, -4) = 3/2 \neq 2/3 = c_r(0, 1; 4, 2)$).
   - Sharp repairs: `Papers.arxiv_2209_14241.crossRatio_neg` and `Papers.arxiv_2209_14241.line_crossRatio_neg` ($c_r(-A, -B; -C, -D) = c_r(A, B; C, D)$).
5. **Section 2, Corollaries 1 and 2 — Argument Order in Inversion Identity (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:902,913`, `arXiv:2209.14241v1`)**:
   - Theorem 7 (`line 847`) is true as stated, whereas line 893 of its proof and Corollaries 1–2 swap the middle arguments to write $c_r(A, C; B, D)$ instead of $c_r(A, B; C, D)$.
   - Counterexample: `Papers.arxiv_2209_14241.erratum5_corollaries1_2_inv_counterexample` ($c_r(1, 3; 2, 4) = -1/3 \neq 4/3 = c_r(1^{-1}, 2^{-1}; 3^{-1}, 4^{-1})$).
   - Sharp repairs: `Papers.arxiv_2209_14241.crossRatio_inv_eq_of_mem_center`, `Papers.arxiv_2209_14241.crossRatio_inv_eq_of_field`, `Papers.arxiv_2209_14241.line_crossRatio_inv_eq_of_mem_center`, and `Papers.arxiv_2209_14241.line_crossRatio_inv_eq_of_pappian`.
6. **Section 2, Theorem 8 — Universal Non-Equality vs. Commutation Criterion (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:919`, `arXiv:2209.14241v1`)**:
   - Compiled statement asserts $c_r(A, B; C, D) \neq c_r(B, A; D, C)$ universally in Desarguesian planes, whereas equality holds iff $r(A, B; C)$ and $r(B, A; D)$ commute (in particular for central points and Pappian planes).
   - Counterexample: `Papers.arxiv_2209_14241.erratum6_theorem8_universal_ineq_counterexample` (over the non-Pappian Desarguesian plane `(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])`, the distinct central collinear points $(0,0), (1,0), (2,0), (3,0)$ satisfy $c_r(A, B; C, D) = c_r(B, A; D, C)$).
   - Sharp repairs: `Papers.arxiv_2209_14241.crossRatio_ne_swap_pairs_iff`, `Papers.arxiv_2209_14241.exists_crossRatio_ne_swap_pairs`, `Papers.arxiv_2209_14241.line_crossRatio_ne_swap_pairs_iff`, and `Papers.arxiv_2209_14241.line_exists_crossRatio_ne_swap_pairs`.
7. **Section 2, Definition 5 ($\infty$ in First Argument) (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:517-518`)**:
   - Compiled consequence states $c_r(\infty, B; C, D) = r^{-1}(C, D; B)$ without assuming $B - D$ and $B - C$ commute (required in noncommutative division rings).
   - Counterexample: `Papers.arxiv_2209_14241.erratum7_projCrossRatio_infty_first_counterexample` ($B = 0, C = i, D = i + j \in \mathbb{H}[\mathbb{Q}]$ gives $1 + k \neq 1 - k$).
   - Sharp repair: `Papers.arxiv_2209_14241.projCrossRatio_infty_first_eq_inv_threePointRatio_iff` and `Papers.arxiv_2209_14241.line_projCrossRatio_infty_first_eq_inv_threePointRatio_pappian`.
8. **Section 2, Definition 5 ($\infty$ in Third Argument) (`ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex:521-522`)**:
   - Compiled consequence states $c_r(A, B; \infty, D) = r(A, B; D)$ instead of $r(B, A; D)$.
   - Counterexample: `Papers.arxiv_2209_14241.erratum8_projCrossRatio_infty_third_counterexample` ($A = 0, B = 1, D = 2$ gives $1/2 \neq 2$).
   - Sharp repair: `Papers.arxiv_2209_14241.projCrossRatio_infty_third_of_ne` and `Papers.arxiv_2209_14241.line_projCrossRatio_infty_eq_threePointRatio`.

## Module Map

- [`Papers/arxiv-2209.14241.lean`](Papers/arxiv_2209_14241/): Top-level public export module for `Papers.arxiv_2209_14241`.
- [`Papers/arxiv-2209.14241/DesarguesPlane.lean`](Papers/arxiv_2209_14241/DesarguesPlane.lean): Incidence geometry of affine, Desarguesian, and Pappian planes; geometric addition and multiplication on `ℓ^{OI}`; auxiliary-point independence.
- [`Papers/arxiv-2209.14241/LineSkewField.lean`](Papers/arxiv_2209_14241/LineSkewField.lean): `DivisionRing (LinePoint P l)` in Desarguesian affine planes and `Field (LinePoint P l)` in Pappian affine planes.
- [`Papers/arxiv-2209.14241/CoordinatePlanes.lean`](Papers/arxiv_2209_14241/CoordinatePlanes.lean): Horizontal axis `RingEquiv` identifications for `(D × D, Configuration.LeftAffineLine D)` and `(K × K, Configuration.AffinePlaneLine K)`, incidence isomorphism transport, non-Pappian rational-quaternion witness, and Euclidean `Example 1` Desargues triangles.
- [`Papers/arxiv-2209.14241/PointRatios.lean`](Papers/arxiv_2209_14241/PointRatios.lean): Center, centralizer, conjugacy classes, 2-point ratios, and 3-point ratios over skew fields.
- [`Papers/arxiv-2209.14241/CrossRatio.lean`](Papers/arxiv_2209_14241/CrossRatio.lean): Affine and projective (`OnePoint K`) cross ratios over skew fields, degenerate properties, and unique realization.
- [`Papers/arxiv-2209.14241/CrossRatioIdentities.lean`](Papers/arxiv_2209_14241/CrossRatioIdentities.lean): Permutation identities, inversion conjugation, and center/centralizer commutation theorems for cross ratios over skew fields.
- [`Papers/arxiv-2209.14241/LineCrossRatio.lean`](Papers/arxiv_2209_14241/LineCrossRatio.lean): Specialization of all ratio and cross-ratio results directly to `LinePoint P (lineOI L hOI)` in Desarguesian and Pappian affine planes.
- [`Papers/arxiv-2209.14241/ErrataCounterexamples.lean`](Papers/arxiv_2209_14241/ErrataCounterexamples.lean): Compiling counterexamples on genuine carriers for the literal source slips in `arXiv:2209.14241v1`, centralizer noncommutativity, Remark 1 non-equalities, and joint non-vacuity checks.
