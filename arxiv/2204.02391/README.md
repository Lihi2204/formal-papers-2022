# Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product (`arXiv:2204.02391v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dave Witte Morris, *Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product* (`arXiv:2204.02391v1`, `HCPushedVertex.tex`).

## Source & Attribution

- **Title**: *Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product*
- **Author(s)**: Dave Witte Morris
- **Copyright**: Copyright © 2022 Dave Witte Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02391 (`arXiv:2204.02391v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, notation, lemma, proposition, theorem, corollary, and remark from `HCPushedVertex.tex` (including Wu's rectangle-deletion theorem `wuRectangleTheorem`, proven constructively here for all `1 ≤ a < m` and `1 ≤ b < n`, and the direct Section 4 proof `wuThm2_direct`) is formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor source statement discrepancies identified, refuted by explicit witnesses, and sharply repaired (see `## Formalization Notes`).

## Modules

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Digraph/VertexPush.lean`: `Digraph.pushVertex`, `Digraph.pushed`, involutive algebra, neighborhood/degree swaps, arc-count invariance, `IsVertexTransitive.hasDirectedHamiltonCycle_pushed_iff`, and `Fin 3` witness (`Digraph.directedCycle_three_pushVertex_witness`).
- `PaperLib/Combinatorics/Digraph/CycleCover.lean`: `Digraph.cycleArc`, `Digraph.ofCycleList`, `Digraph.IsVertexDisjointCycleCover`, degree-1 and directed 1-factor characterizations, single-orbit Hamiltonicity criterion (`Digraph.IsVertexDisjointCycleCover.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one`), and `Digraph.directedCycle` symmetry/arc-count lemmas.

### Paper Modules (`Papers/arxiv_2204_02391/`)

All paper declarations live inside `namespace Papers.arxiv_2204_02391` and are re-exported by `Papers/arxiv_2204_02391.lean`:

- `Papers/arxiv_2204_02391/ChineseRemainder.lean`: `IsCrtRep`, `crtRep`, `crtRepTop`, sharp diagonal shift (`crtRep_sub_one_sub_one`, `counterexample_crtRep_diff_one_one`), L-boundary minimum `wuMinTop` (`inf_puncturedBox_eq_wuMinTop`), `WuArithCond`, `PushedArithCond`, equivalence `wuArithCond_two_two_or_swap_iff_pushedArithCond`, `m = 3` characterization `pushedArithCond_three_iff`, and arithmetic benchmarks.
- `Papers/arxiv_2204_02391/TorusDefs.lean`: `boxProd` (recalling `Digraph.boxProd`), `torus m n`, `rectSet m n a b`, `puncturedTorus m n a b`, `puncturedTorusCommIso`, and modular `Fin` bridges.
- `Papers/arxiv_2204_02391/KnotClass.lean`: `travelsRight`, `travelsUp`, `travelRightCount`, `travelUpCount`, universal-cover anti-diagonal staircase theory, `knotClass`, Curran–Witte's single-cycle gcd criterion (`hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one`), and Gallian's non-Hamiltonicity theorem (`not_hasDirectedHamiltonCycle_torus_of_coprime`).
- `Papers/arxiv_2204_02391/CycleCoverTorus.lean`: Rankin–Housman–Wu arc-forcing (`arcForcing_right`, `arcForcing_right_back`, `arcForcing_up`, `arcForcing_up_back`) and cycle-cover uniqueness (`uniqueCycleCover_of_ne_univ`, `uniqueCycleCover_puncturedTorus`, `uniqueCycleCover_puncturedTorus_two_two`).
- `Papers/arxiv_2204_02391/TorusSurgery.lean`: vertex-push surgery (`pushedIffDeleted`) and exact two-to-one Hamilton cycle-cover correspondence (`exists_unique_pair_hamiltonCycleCovers_pushedVertex`).
- `Papers/arxiv_2204_02391/SmallCases.lean`: Klerlein–Carr `m = 2` classification (`pushedTorus_two_hamiltonian_iff`, `torus_two_two_and_pushed_hamiltonian`).
- `Papers/arxiv_2204_02391/WuCharacterization.lean`: `WuCycleCoverCond`, `SpanCycleCoverCond`, floor equivalence `wuArithCond_iff_wuFloorCond`, constructive proof of Wu's rectangle-deletion theorem (`wuRectangleTheorem`, `wuRectangleTheorem_floor`) for `1 ≤ a < m, 1 ≤ b < n` + boundary witness `counterexample_wuRectangleTheorem_boundary`, `exists_cycleCover_puncturedTorus_two_two_iff`, sharp travel-count dichotomy (`travelCount_puncturedTorus_two_two`) + `(5, 3)` counterexample (`counterexample_spanIff_travelRightCount`), and Section 3 derivation (`wuThm2_of_wuThm`).
- `Papers/arxiv_2204_02391/MainTheorem.lean`: Section 4 direct proof (`wuThm2_direct`, `wuThm2`), Proposition 1.1 (`pushedTorus_hamiltonian_iff`, `pushedTorus_hamiltonian_iff_le`), Corollary 1.2 (`not_pushedTorus_hamiltonian_of_torus_hamiltonian`), Remarks 1.3 (`remark_small_m_two_classification`, `pushedTorus_three_hamiltonian_iff`, `pushedTorus_three_five_hamiltonian`), Remark 2.4(1) (`existsUnique_hamiltonCycleCover_puncturedTorus`, `exists_unique_pair_hamiltonCycleCovers_pushedTorus`), and sharpness witnesses (`(3, 6)`, `(3, 4)`, `(5, 8)`).

## Source Mapping

| Source Item (`HCPushedVertex.tex`) | Line(s) | Lean Declaration(s) |
| --- | --- | --- |
| Notation 0.1 (`a_{m,n}(i, j)`) | 117–126 | `IsCrtRep`, `crtRep`, `crtRepTop`, `exists_isCrtRep_iff`, `IsCrtRep.unique` |
| Notation 0.2 (`\vec{C}_m`) | 128–130 | `Digraph.directedCycle` |
| Definition 0.3 (`P(X)`) | 132–135 | `Digraph.pushVertex`, `Digraph.pushed`, `Digraph.IsVertexTransitive.hasDirectedHamiltonCycle_pushed_iff` |
| Definition 0.4 (`X \Box Y`) | 137–145 | `Digraph.boxProd` (`boxProd`), `torus` |
| Proposition 1.1 | 151–162 | `pushedTorus_hamiltonian_iff`, `pushedTorus_hamiltonian_iff_cond` |
| Corollary 1.2 | 176–178 | `not_pushedTorus_hamiltonian_of_torus_hamiltonian` |
| Remark 1.3(1) (`m = 2`) | 183–185 | `pushedTorus_two_hamiltonian_iff`, `torus_two_two_and_pushed_hamiltonian` |
| Remark 1.3(2) | 186–187 | `pushedTorus_three_hamiltonian_iff`, `pushedTorus_three_hamiltonian_iff_of_three_le` |
| Remark 1.3(3) & Figure 1 | 188–217 | `pushedTorus_hamiltonian_iff_le`, `pushedTorus_three_five_hamiltonian` |
| Notation 2.1 (`R_{a,b}`, `\smallsetminus`) | 226–232 | `rectSet`, `puncturedTorus` |
| Lemma 2.2 | 236–384 | `pushedIffDeleted`, `pushedVertex_hasDirectedHamiltonCycle_iff` |
| Theorem 2.3 | 390–399 | `wuRectangleTheorem`, `wuRectangleTheorem_floor`, `counterexample_wuRectangleTheorem_boundary` |
| Remark 2.4(1) (`\label{UniqueCycles}` & 2 cycles) | 403–406 | `existsUnique_hamiltonCycleCover_puncturedTorus`, `exists_unique_pair_hamiltonCycleCovers_pushedTorus` |
| Corollary 2.5 | 414–429 | `wuThm2`, `wuThm2_direct`, `wuThm2_of_wuThm` |
| Section 3 | 434–494 | `wuArithCond_two_two_or_swap_iff_pushedArithCond`, `crtRep_sub_one_sub_one`, `wuThm2_of_wuThm` |
| Definition 4.1 (cycle cover) | 502–504 | `Digraph.IsVertexDisjointCycleCover`, `Digraph.isVertexDisjointCycleCover_iff_outDegree_inDegree_eq_one` |
| Definition 4.2 | 506–508 | `travelsRight`, `travelsUp`, `travelRightCount`, `travelUpCount` |
| Lemma 4.3 | 513–533 | `arcForcing_right`, `arcForcing_right_back`, `arcForcing_up`, `arcForcing_up_back`, `arcForcing_two_two_*` |
| Lemma 4.4 | 535–565 | `uniqueCycleCover_of_ne_univ`, `uniqueCycleCover_puncturedTorus`, `uniqueCycleCover_puncturedTorus_two_two` |
| Lemma 4.5 | 567–674 | `exists_cycleCover_puncturedTorus_two_two_iff`, `travelCount_puncturedTorus_two_two`, `counterexample_spanIff_travelRightCount` |
| Section 4 (`\label{CycleIffGcd}` & direct proof) | 676–704 | `knotClass`, `hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one`, `wuThm2_direct` |

## Formalization Notes

1. **Diagonal-shift exception condition in `HCPushedVertex.tex:454-458` (`\label{SpanIffPf-diff}`, `arXiv:2204.02391v1`)**:
   The display `(3.3)` states $a_{m,n}(i - 1, j - 1) = a_{m,n}(i, j) - 1$ *"unless $i \equiv j \equiv 0 \pmod{\mathrm{lcm}(m, n)}$"*. Because $a_{m,n}(0, 0) = \mathrm{lcm}(m, n)$ whereas $a_{m,n}(1, 1) = 1$, wrap-around actually occurs when $i \equiv 1 \pmod{m}$ and $j \equiv 1 \pmod{n}$ (refuted at $(m, n, i, j) = (3, 5, 1, 1)$ by `Papers.arxiv_2204_02391.counterexample_crtRep_diff_one_one`, where $a_{3,5}(0, 0) = 15 \ne 0 = a_{3,5}(1, 1) - 1$, and sharply repaired in `Papers.arxiv_2204_02391.crtRep_sub_one_sub_one`). Every application in `\label{SpanIffPf-12=01}` and Section 4 satisfies $\neg(i \equiv 1 \pmod{m} \land j \equiv 1 \pmod{n})$, so all downstream conclusions hold.

2. **Right-travel count in the final sentence of Lemma 4.5 (`HCPushedVertex.tex:572-573`, `arXiv:2204.02391v1`)**:
   Lemma 4.5 states that whenever $(\vec{C}_m \Box \vec{C}_n) \smallsetminus R_{2,2}$ has a spanning vertex-disjoint cycle cover, the number of vertices traveling by $(1, 0)$ is twice $\min\{a_{m,n}(-2, 0), a_{m,n}(0, -2)\}$. That formula holds when $a_{m,n}(0, -2) < a_{m,n}(-2, 0)$ (for instance $(m, n) = (3, 5)$, verified in `Papers.arxiv_2204_02391.nonvacuity_spanIff_two_two` with `travelRightCount H = 6`), whereas in the swapped regime $a_{m,n}(-2, 0) < a_{m,n}(0, -2)$ it is the number of vertices traveling by $(0, 1)$ (`travelUpCount H`) that equals $2\,a_{m,n}(-2, 0)$, while `travelRightCount H` equals $mn - 4 - 2\,a_{m,n}(-2, 0)$. This is refuted at $(m, n) = (5, 3)$ by `Papers.arxiv_2204_02391.counterexample_spanIff_travelRightCount` (`travelRightCount H = 5 ≠ 6 = 2 * min 3 10`) and sharply repaired for all $m, n \ge 3$ in `Papers.arxiv_2204_02391.travelCount_puncturedTorus_two_two`. All downstream results (`wuThm2_direct`, `pushedTorus_hamiltonian_iff`, `not_pushedTorus_hamiltonian_of_torus_hamiltonian`) reduce to the $a_{m,n}(0, -2) < a_{m,n}(-2, 0)$ case by symmetry and remain unaffected.

3. **Proper-rectangle domain in Theorem 2.3 (`HCPushedVertex.tex:229, 390-399`, `arXiv:2204.02391v1`)**:
   Notation 2.1 defines $R_{a,b} = \{0, \dots, a-1\} \times \{0, \dots, b-1\} \subseteq V(\vec{C}_m \Box \vec{C}_n)$ implicitly as a proper rectangle with $1 \le a < m$ and $1 \le b < n$. Theorem `wuRectangleTheorem` establishes Wu's equivalence constructively across all $1 \le a < m, 1 \le b < n$, while `counterexample_wuRectangleTheorem_boundary` records that at the degenerate boundary $(m, n, a, b) = (3, 3, 3, 2)$ the deleted torus reduces to a single horizontal $3$-cycle (`HasDirectedHamiltonCycle`) even though both `WuArithCond 3 3 3 2` and `WuArithCond 3 3 2 3` fail.
