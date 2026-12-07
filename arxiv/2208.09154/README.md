# Formalization of `arXiv:2208.09154v1`: *Molecular trees with extremal values of the second Sombor index*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled text (`lines 1–385`, stopping at `\end{document}`) of `the_second_Sombor_index.tex` (`arXiv:2208.09154v1`).

### 1. Boundary Condition in Theorem 3.2 (lines 200–203)

- **Source statement:** Theorem 3.2 states that for any tree $T$ with $n > 1$ vertices,
  $$\frac{6}{5} \le SO_2(T) \le \frac{(n^2 - 2 n)(n - 1)}{n^2 - 2 n + 2},$$
  with left equality iff $T \cong P_n$ and right equality iff $T \cong S_n$.
- **Discrepancy:** At $n = 2 > 1$, the unique $2$-vertex tree $P_2 \cong S_2$ has two adjacent vertices of degree $1$, so $SO_2(P_2) = 0 < \frac{6}{5}$. In the source proof (`line 214`), pendant edges are assumed to have endpoint degrees $1$ and $d \ge 2$, which requires $n \ge 3$ (when $n \ge 3$, no two leaves can be adjacent in a connected tree). The upper bound holds for all $n \ge 2$ (evaluating to $0$ at $n = 2$), while the lower bound $\frac{6}{5} \le SO_2(T)$ and its path characterization require $n \ge 3$.
- **Lean counterexample (`Papers/arxiv_2208_09154/ExtremalBounds.lean`):**
  `Papers.arxiv_2208_09154.not_six_fifths_le_secondSomborIndex_pathGraph_two` proves `(pathGraph 2).IsTree`, `1 < Fintype.card (Fin 2)`, `(pathGraph 2).secondSomborIndex = 0`, and `¬((6 / 5 : ℝ) ≤ (pathGraph 2).secondSomborIndex)`.
- **Repaired formal statements:**
  - `SimpleGraph.secondSomborIndex_le_star_bound_of_isTree` and `SimpleGraph.secondSomborIndex_eq_star_bound_iff_iso_starGraph` (`PaperLib/Combinatorics/TopologicalIndex/SecondSombor.lean`) prove the sharp upper bound and star characterization for all `2 ≤ Fintype.card V`.
  - `Papers.arxiv_2208_09154.secondSomborIndex_tree_bounds` (`Papers/arxiv_2208_09154/ExtremalBounds.lean`) proves the complete lower and upper bounds with both equality characterizations for all `3 ≤ Fintype.card V`.

### 2. Intermediate Algebraic Coefficients in Section 3 Proof Equations (lines 280, 289, 304, 314, 319)

None of these intermediate proof typos affect the final bounds or equality classes of Theorem 3.3, which is sound as stated for all $n \ge 5$, though they invalidate the printed intermediate expressions when evaluated on concrete molecular trees:

1. **Formula for $n_2$ in Eq. (9) (line 280):**
   The text prints $+\frac{7 m_{13}}{12}$ for the coefficient of $m_{13}$ in $n_2$. Solving $2 n_2 = m_{12} + 2 m_{22} + m_{23} + m_{24}$ together with $m_{24} = \frac{n - 5}{2} + \frac{m_{12}}{2} + \frac{m_{13}}{6} - \dots$ gives $+\frac{m_{13}}{12}$ instead.
   - **Lean witness (`ExtremalBounds.lean`):** `Papers.arxiv_2208_09154.degreeCount_two_ne_printed_eqt5_twoMethylHeptaneGraph` verifies on the 8-vertex molecular tree `twoMethylHeptaneGraph` ($n_2 = 4$, $m_{13} = 2$) that the printed formula evaluates to $5 \ne 4$, whereas `Papers.arxiv_2208_09154.IsMolecularTree.degreeCount_two_cast_eq` holds identically for all molecular trees of order $n \ge 3$.
2. **Coefficient of $m_{22}$ in Eqs. (10) & (12) (lines 289, 314):**
   The text prints $-\frac{64 m_{22}}{85}$ in the deficit expansion of $SO_2(T)$, whereas substituting $m_{14}$ and $m_{24}$ from Eq. (9) into Eq. (7) yields
   $$-\frac{15}{17} \cdot \frac{1}{2} - \frac{3}{5} \cdot \frac{1}{2} = -\frac{126}{170} = -\frac{63}{85}.$$
   - **Lean witness (`ExtremalBounds.lean`):** `Papers.arxiv_2208_09154.secondSomborIndex_ne_printed_eqt3_pathGraph_five` proves on `pathGraph 5` ($n = 5$, $n_3 = 0$, $m_{22} = 2$) that $SO_2(P_5) = \frac{6}{5} \ne \frac{20}{17}$ (the value produced by $-\frac{64 m_{22}}{85}$), while `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_eq_penalty_sub` and `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_eq_of_degreeCount_three_eq_zero` prove the exact $-\frac{63 m_{22}}{85}$ identity.
3. **Printed constant & congruence slips (`lines 304, 319`):**
   Line 304 prints $\frac{126 n - 35}{170}$ instead of $\frac{126 n - 30}{170}$ (correctly stated in Theorem 3.3 line 246 and line 289), and line 319 prints $n \equiv 1 \pmod 4$ inside the $n \equiv 2 \pmod 4$ Case 1 paragraph.
   - **Lean witness (`ExtremalBounds.lean`):** `Papers.arxiv_2208_09154.not_secondSomborIndex_starGraph_five_le_printed_bound` verifies on `starGraph (0 : Fin 5)` ($n = 5 \equiv 1 \pmod 4$) that $SO_2(S_5) = \frac{60}{17} = \frac{126 \cdot 5 - 30}{170}$, exceeding both $\frac{126 \cdot 5 - 35}{170}$ and $\frac{126 \cdot 5 - 102}{170}$, while `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_one` and `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_two` establish the sharp bounds.

### 3. Omitted $m_{44} = 0$ Condition in the Verbal Prose for $\mathcal{T}_2$ and $\mathcal{T}_3$ (lines 237, 239)

- **Source text:** In both line 237 ($\mathcal{T}_2$) and line 239 ($\mathcal{T}_3$), the sentence begins with a vertex-adjacency description of degree-`2` and degree-`3` vertices followed by *"i.e., $T$ is a tree with ... $m_{44} = 0$"*. Unlike line 235 ($\mathcal{T}_1$), the prose preceding *"i.e."* does not explicitly mention *"and no two vertices of degree 4 are mutually adjacent"*.
- **Discrepancy:** The explicit *"i.e."* $m_{ij}$-specifications in lines 237 and 239 (as well as lines 319 and 356 of the proof) are the operative definitions of $\mathcal{T}_2$ and $\mathcal{T}_3$: without $m_{44} = 0$, non-extremal molecular trees with adjacent degree-`4` vertices satisfy all stated verbal vertex-adjacency clauses.
- **Lean witnesses (`ExtremalBounds.lean`):**
  - `Papers.arxiv_2208_09154.exists_molecularTree_mod_two_adj_four_four_not_extremal` constructs an 18-vertex molecular tree ($18 \equiv 2 \pmod 4$, $m_{44} = 4$) satisfying every vertex-adjacency clause prior to *"i.e."* on line 237 yet having $SO_2 = \frac{927}{85} < \frac{1083}{85} = \frac{126 \cdot 18 - 102}{170}$.
  - `Papers.arxiv_2208_09154.exists_molecularTree_mod_three_adj_four_four_not_extremal` constructs a 19-vertex molecular tree ($19 \equiv 3 \pmod 4$, $m_{44} = 4$) satisfying every vertex-adjacency clause prior to *"i.e."* on line 239 yet having $SO_2 = \frac{4924}{425} < \frac{5704}{425} = \frac{315 \cdot 19 - 281}{425}$.
- **Repaired formal statements (`Defs.lean`):** `Papers.arxiv_2208_09154.isExtremalMolecularTree2_iff_structural` and `Papers.arxiv_2208_09154.isExtremalMolecularTree3_iff_structural` prove exact equivalence between the explicit $m_{ij}$-definitions and the structural vertex-adjacency descriptions augmented with non-adjacency of degree-`4` vertices (`∀ u v, T.Adj u v → ¬(T.degree u = 4 ∧ T.degree v = 4)`).

### 4. Omitted Tuples in Table 4 (lines 331–351)

- **Source text:** Table 4 is titled *"All $(m_{13}, m_{23}, m_{33}, m_{34})$ satisfy $m_{13} + m_{23} + 2 m_{33} + m_{34} = 3$"* and lists 10 solutions together with 6-decimal approximations of $t = \frac{11}{85} m_{13} + \frac{58}{221} m_{23} + \frac{47}{85} m_{33} + \frac{96}{425} m_{34}$.
- **Discrepancy:** There are 13 nonnegative integer solutions to $m_{13} + m_{23} + 2 m_{33} + m_{34} = 3$; Table 4 omits $(3, 0, 0, 0)$ (impossible in a connected tree on $n \ge 5$ vertices with $n_3 = 1$), $(0, 3, 0, 0)$ (realized by a 7-vertex molecular tree with $t = \frac{174}{221} > \frac{206}{425}$), and $(0, 0, 0, 3)$ (realized by a 13-vertex molecular tree with $t = \frac{288}{425} > \frac{206}{425}$), and the 10 printed 6-decimal approximations in the $t$ column lie $5.3 \times 10^{-7}$ to $3.4 \times 10^{-5}$ below the exact rational values (e.g., $\frac{576}{1105} \approx 0.521267$ is printed as $0.521233$).
- **Lean witnesses (`ExtremalBounds.lean`):**
  - `Papers.arxiv_2208_09154.exists_molecularTree_table_four_omitted` exhibits a 13-vertex molecular tree with $n_3 = 1$ and $(m_{13}, m_{23}, m_{33}, m_{34}) = (0, 0, 0, 3)$.
  - `Papers.arxiv_2208_09154.exists_molecularTree_table_four_omitted_m23` exhibits a 7-vertex molecular tree with $n_3 = 1$ and $(m_{13}, m_{23}, m_{33}, m_{34}) = (0, 3, 0, 0)$.
- **Repaired formal statement (`ExtremalBounds.lean`):** `Papers.arxiv_2208_09154.IsMolecularTree.penalty_three_ge_of_degreeCount_three_eq_one` proves the exact rational minimum $\frac{206}{425}$ over all valid molecular trees of order $n \ge 5$ with $n_3 = 1$, excluding $(3, 0, 0, 0)$ via `Papers.arxiv_2208_09154.IsMolecularTree.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one`.

## Source & Attribution

- **Title:** Molecular trees with extremal values of the second Sombor index
- **Authors:** Zikai Tang and Hanyuan Deng
- **Copyright:** Copyright © 2022 Zikai Tang and Hanyuan Deng (retained under the source license)
- **Source:** [arXiv:2208.09154](https://arxiv.org/abs/2208.09154) (`arXiv:2208.09154v1`, submitted 2022-08-19, `math.CO`)
- **Compiled TeX Scope:** `the_second_Sombor_index.tex`, lines 1–385 (stopping at `\end{document}`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This directory (`Papers/arxiv_2208_09154/`, [`Papers/arxiv_2208_09154.lean`](Papers/arxiv_2208_09154/), and the accompanying reusable second Sombor index module) is an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, theorems, examples, and proofs have been translated and formalized in Lean 4, with documented boundary/equation refinements noted in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Truthful Scope

All formalized theorems are machine-checked in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only; zero custom axioms, zero megatheorems, and zero `sorry`s).

- **Formalized mathematical content:**
  - **Section 1 & Section 3 (Extremal bounds on graphs, trees, and molecular trees):** Definition of the second Sombor index $SO_2(G)$ and molecular trees ($\mathcal{C}T_n$), squared-degree ratio identities (Eq. (6)), general graph bounds $0 \le SO_2(G) \le m (\Delta^2 - \delta^2)/(\Delta^2 + \delta^2)$ with componentwise regularity and edge-ratio equality characterizations (Theorem 3.1), general tree bounds for $n \ge 3$ with equality characterizations and the $n = 2$ boundary witness $P_2$ (Theorem 3.2), the linear handshaking/incidence elimination system (Eqs. (7)–(10)), exact degree-`3` deficit case analysis ($n_3 = 0$, $n_3 = 1$, $n_3 \ge 2$), the four extremal molecular-tree classes $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$ (both edge-degree-count and vertex-adjacency characterizations), unified sharp bounds on molecular trees for every order $n \ge 5$ (Theorem 3.3), and constructive realizations attaining both bounds for all $n \ge 5$.
  - **Section 2 (Mathematical structure of Table 1):** Concrete `SimpleGraph (Fin 8)` molecular-tree constructions for all 18 octane isomers, exact rational values and 4-decimal bounds matching Table 1, and formal proofs that the two degenerate pairs (`3-methyl-heptane` / `4-methyl-heptane` and `3,4-dimethyl-hexane` / `2-methyl-3-ethyl-pentane`) are non-isomorphic trees sharing identical `degreeCount`, `edgeDegreeCount`, and `secondSomborIndex` values.
- **Outside formal scope (empirical chemistry & statistics):** Experimental physicochemical measurements (`AcenFac`, `S`, `SNar`, `HNar`) retrieved from an external chemical dataset, empirical linear regression fits (Section 2, Eqs. (2)–(5)), and statistical squared correlation coefficients $R^2$ (Tables 2–3) are empirical data analysis rather than mathematical theorems and are not formalized. An uncompiled draft table appearing after `\end{document}` in the source file is also excluded.

---

## Module Map

| Component | Formal Scope | File |
|:--- |:--- |:--- |
| Umbrella module | Re-exports all paper modules (`Defs`, `OctaneIsomers`, `ExtremalBounds`) | [`Papers/arxiv_2208_09154.lean`](Papers/arxiv_2208_09154/) |
| Reusable theory | `secondSomborWeight`, `secondSomborIndex`, `edgeDegreeCount_one_one_eq_zero_of_isTree`, general graph bounds, `pathGraph`/`starGraph` evaluations, sharp tree bounds | [`PaperLib/Combinatorics/TopologicalIndex/SecondSombor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/SecondSombor.lean) |
| Molecular trees & classes | `IsMolecularTree`, `degreeCount`, handshaking/incidence elimination system, $\mathcal{T}_0$–$\mathcal{T}_3$ dual characterizations, constructive realizations for all $n \ge 5$ | [`Defs.lean`](Papers/arxiv_2208_09154/Defs.lean) |
| Octane isomers (Section 2) | All 18 `Fin 8` octane trees, exact rational & Table 1 evaluations, non-isomorphic equal-$SO_2$ pairs, extremal 8-vertex witnesses | [`OctaneIsomers.lean`](Papers/arxiv_2208_09154/OctaneIsomers.lean) |
| Extremal bounds (Section 3) | Eq. (6), Theorems 3.1–3.3, Case 1/Case 2 deficit optimization, `n ≥ 5` attainability, discrepancy witnesses | [`ExtremalBounds.lean`](Papers/arxiv_2208_09154/ExtremalBounds.lean) |
| Formalization notes | Documented discrepancies in `arXiv:2208.09154v1` with Lean witnesses and amended theorems | `## Formalization Notes` |

---

## Key Formalized Results

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1) | `SimpleGraph.secondSomborIndex`, `SimpleGraph.secondSomborIndex_eq_degreeTopologicalIndex` |
| Table 1 & line 92 | `Papers.arxiv_2208_09154.octaneGraph`, ..., `Papers.arxiv_2208_09154.twoTwoThreeThreeTetramethylbutaneGraph`, `Papers.arxiv_2208_09154.threeMethylHeptane_fourMethylHeptane_degenerate`, `Papers.arxiv_2208_09154.threeFourDimethylHexane_twoMethylThreeEthylPentane_degenerate` |
| Eq. (6) | `Papers.arxiv_2208_09154.secondSomborIndex_eq_sum_max_sq_div_min_sq`, `Papers.arxiv_2208_09154.secondSomborIndex_eq_card_edgeFinset_sub_sum` |
| Theorem 3.1 (lines 195–198) | `Papers.arxiv_2208_09154.secondSomborIndex_bounds_and_eq_iff_mul`, `Papers.arxiv_2208_09154.secondSomborIndex_bounds_and_eq_iff` |
| Theorem 3.2 | `Papers.arxiv_2208_09154.secondSomborIndex_tree_bounds` (`n ≥ 3`), `SimpleGraph.secondSomborIndex_le_star_bound_of_isTree` (`n ≥ 2`), `Papers.arxiv_2208_09154.not_six_fifths_le_secondSomborIndex_pathGraph_two` |
| Classes $\mathcal{T}_0$–$\mathcal{T}_3$ (lines 233–239) | `Papers.arxiv_2208_09154.IsExtremalMolecularTree0`..`3`, `Papers.arxiv_2208_09154.isExtremalMolecularTree0_iff_structural`..`3_iff_structural`, `Papers.arxiv_2208_09154.exists_isExtremalMolecularTree` |
| Eqs. (7)–(10) | `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_eq_edgeDegreeCount_linear`, `Papers.arxiv_2208_09154.IsMolecularTree.edgeDegreeCount_one_four_cast_eq`, `Papers.arxiv_2208_09154.IsMolecularTree.degreeCount_two_cast_eq`, `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_eq_penalty_sub` |
| Table 4 & Eq. (13) | `Papers.arxiv_2208_09154.IsMolecularTree.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one`, `Papers.arxiv_2208_09154.IsMolecularTree.penalty_three_ge_of_degreeCount_three_eq_one`, `Papers.arxiv_2208_09154.IsMolecularTree.penalty_gt_of_two_le_degreeCount_three` |
| Theorem 3.3 | `Papers.arxiv_2208_09154.molecularTreeUpperBound`, `Papers.arxiv_2208_09154.IsMolecularTree.secondSomborIndex_bounds`, `Papers.arxiv_2208_09154.exists_molecularTree_attaining_bounds` |
