# Formalization of arXiv:2209.00712v2 — *Lattice Size in Higher Dimension*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, and Jenya Soprunova, *Lattice Size in Higher Dimension*, Involve 17 (2024), 153–162 ([arXiv:2209.00712](https://arxiv.org/abs/2209.00712), `arXiv:2209.00712v2`)
- **Source**: `ls-dim-d.tex`
- **Root umbrella**: `Papers/arxiv_2209_00712.lean` (`Papers.arxiv_2209_00712`)
- **Namespace**: `Papers.arxiv_2209_00712` (all paper declarations isolated inside this namespace)
- **Shared library foundations used**:
  - `PaperLib.Combinatorics.LatticePolytope.{Ehrhart,ShiftedPolytope,ConvexScaling,Unimodular,LatticeSize}` and `TauCeti.Analysis.Convex.CoordinateSimplex`

## Source & Attribution

- **Title**: *Lattice Size in Higher Dimension*
- **Author(s)**: Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, Jenya Soprunova
- **Copyright**: Copyright © 2022–2024 Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, Jenya Soprunova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00712 (`arXiv:2209.00712v2`); DOI: https://doi.org/10.2140/involve.2024.17.153; Involve 17 (2024) 153-162
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Introductory Definitions & First Lemmas (`IntroLemmas.lean`)**:
   - Recalls in `namespace Papers.arxiv_2209_00712` the Section 1 equivalence between simplex lattice size $\mathrm{ls}_\Delta(P)$ and the minimum of the functional $l_1(L(P))$ over unimodular affine equivalences $L$ (`latticeSizeSimplex_eq_min_l1Size`), together with all six parts of Lemma 2.1 (`introLemma1_part1` through `introLemma1_part6`) and all three parts of Lemma 2.2 (`introLemma2_part1` through `introLemma2_part3`), over canonical lattice-polytope carriers in `PaperLib.Combinatorics.LatticePolytope.{Unimodular,LatticeSize}` and `TauCeti.coordinateSimplex`.
2. **The Simplex Family $T_{p_1 \dots p_d}$ (`Defs.lean`, `SimplexGeometry.lean`)**:
   - Defines $T_{p_1 \dots p_d} = \mathrm{conv}\{e_1, \dots, e_{d+1}, (p_1, \dots, p_d, 1)\} \subset \mathbb{R}^{d+1}$ (`simplexT`), $\alpha = \sum_{i < d} p_i$ (`simplexTAlpha`), $k = \lfloor (p_d - 2)/(\alpha + 1) \rfloor$ (`simplexTK`, proved equal to the real floor in `intCast_simplexTK_eq_floor`), and the directional-width vertex interface (`dirLatticeWidth_simplexT_le_iff`).
   - Characterizes membership (`mem_simplexT_iff`) and extreme points (`extremePoints_simplexT_of_ne_zero`, `extremePoints_simplexT_zero`), proves lattice width $\mathrm{w}(T_{p_1 \dots p_d}) = 1$ (`latticeWidth_simplexT_eq_one`) and emptiness iff $\gcd(p_1, \dots, p_d) = 1$ (`isEmptyLatticePolytope_simplexT_iff`) for all $p \neq 0$ (plus the $p = 0$ edge cases `latticeWidth_simplexT_zero` and `isEmptyLatticePolytope_simplexT_zero`), and computes exact lattice lengths of every edge of $T_{p_1 \dots p_d}$.
3. **Explicit Upper Bounds (`UpperBound.lean`)**:
   - Constructs the unimodular matrix `upperBoundMatrix` $\in \mathrm{GL}(d + 1, \mathbb{Z})$ (Proposition 3.1), proves explicit containment of its affine image inside both $(k + 3)\Delta$ and $[0, k + 2]^{d+1}$, and deduces $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) \le k + 3$ and $\mathrm{ls}_\square(T_{p_1 \dots p_d}) \le k + 2$ under $d \ge 1$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$.
4. **Lower Bounds, Main Theorems, Edge Cases & Witnesses (`LowerBoundLemmas.lean`, `Main.lean`, `ErrataAndWitnesses.lean`)**:
   - Proves generalized versions of Lemma 3.2 (`lemma1_entry_mem`) and Lemma 3.3 (`lemma2_dirLatticeWidth_eq`), dropping the unused primitivity hypothesis on $h \in \mathbb{Z}^{d+1}$, normalizes column $d$ of unimodular matrices witnessing $l_1(A T_{p_1 \dots p_d}) \le k + 2$ (`exists_normMatrix_l1Size_le_and_col_eq`), and rules out the $d = 2$ cases $p_2 = p_1^2$ and $p_2 = p_1^2 - p_1$.
   - Establishes Theorem 3.4 (`latticeSizeSimplex_simplexT_eq`: $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) = k + 3$ for $d \ge 2$, plus the exact $d = 1$ formula `latticeSizeSimplex_simplexT_finOne`), Theorem 3.5 (`latticeSizeCube_simplexT_eq`: $\mathrm{ls}_\square(T_{p_1 \dots p_d}) = k + 2$, holding for all $d \ge 1$ without requiring $p_i > 0$), the simultaneous attainment remark (`exists_matrix_simultaneous_latticeSize_simplexT`), counterexamples for the two missing-hypothesis edge cases (`erratum_main1_dim_one`, `erratum_intro_latticeWidth_zero`, `erratum_intro_emptiness_zero`), and three joint intended-domain non-vacuity witnesses (`witness_simplexT_one_two_seven`, `witness_simplexT_two_two`, `witness_simplexT_two_four`).

## Source-to-Lean Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2209_00712`.

| Paper Item (`ls-dim-d.tex`, `arXiv:2209.00712v2`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 defs: lattice polytopes, primitive segments, lattice length, empty polytopes, unimodular maps, $\mathrm{w}_h$, $\mathrm{w}$, $\mathrm{ls}_\Delta$, Equation (1.1), $\mathrm{ls}_\square$ (lines 185–236) | `PaperLib.Combinatorics.LatticePolytope.{Unimodular,LatticeSize}`, `IntroLemmas.lean` | `LatticePolytope.{IsLatticePolytope,IsPrimitiveSegment,latticeSegmentLength,IsEmptyLatticePolytope,IsUnimodularAffineEquiv,dirLatticeWidth,latticeWidth,l1Size,latticeSizeSimplex,latticeSizeCube}`, `Papers.arxiv_2209_00712.latticeSizeSimplex_eq_min_l1Size` |
| Sec. 1 intro: $T_{p_1 \dots p_d}$, width $1$, emptiness iff $\gcd = 1$ (lines 277–286) | `Defs.lean`, `SimplexGeometry.lean`, `ErrataAndWitnesses.lean` | `simplexT`, `latticeWidth_simplexT_eq_one`, `latticeWidth_simplexT_zero`, `isEmptyLatticePolytope_simplexT_iff`, `isEmptyLatticePolytope_simplexT_zero`, `erratum_intro_latticeWidth_zero`, `erratum_intro_emptiness_zero` |
| Sec. 2, Lemma 2.1 (1)–(6) (lines 296–327) | `IntroLemmas.lean` | `introLemma1_part1`, `introLemma1_part2`, `introLemma1_part3`, `introLemma1_part4`, `introLemma1_part5`, `introLemma1_part6` |
| Sec. 2, Lemma 2.2 (1)–(3) (lines 330–353) | `IntroLemmas.lean` | `introLemma2_part1`, `introLemma2_part2`, `introLemma2_part3` |
| Sec. 3 defs: $T_{p_1 \dots p_d}$, $\alpha$, $k$ (lines 359–362) | `Defs.lean` | `simplexT`, `simplexTAlpha`, `simplexTK`, `intCast_simplexTK_eq_floor` |
| Sec. 3, Proposition 3.1 (lines 366–403) | `UpperBound.lean` | `upperBoundMatrix`, `upperBoundMatrix_simplexT_subset_smul_coordinateSimplex`, `l1Size_upperBoundMatrix_simplexT_le`, `latticeSizeSimplex_simplexT_le` |
| Sec. 3, Lemma 3.2 (lines 407–428) | `LowerBoundLemmas.lean` | `lemma1_entry_mem` |
| Sec. 3, Lemma 3.3 (lines 430–447) | `LowerBoundLemmas.lean` | `lemma2_dirLatticeWidth_eq` |
| Sec. 3, Theorem 3.4 (lines 449–509) | `LowerBoundLemmas.lean`, `Main.lean`, `ErrataAndWitnesses.lean` | `exists_normMatrix_l1Size_le_and_col_eq`, `dir_eq_of_simplexT_sq_le`, `coord_zero_of_simplexT_sq_sub_lt`, `latticeSizeSimplex_simplexT_eq`, `latticeSizeSimplex_simplexT_finOne`, `erratum_main1_dim_one` |
| Sec. 3, Theorem 3.5 (lines 513–525) | `UpperBound.lean`, `Main.lean` | `upperBoundMatrix_simplexT_subset_smul_unitCube`, `latticeSizeCube_simplexT_le`, `latticeSizeCube_simplexT_eq` |
| Sec. 3, Remark on simultaneous matrix (line 527) | `Main.lean` | `exists_matrix_simultaneous_latticeSize_simplexT` |

## Formalization Notes

This section documents two minor missing-hypothesis edge cases in `ls-dim-d.tex` (`arXiv:2209.00712v2`, *Lattice Size in Higher Dimension*, Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, and Jenya Soprunova, Involve 17 (2024), 153–162), together with their Lean 4 counterexamples (proved under standard Lean axioms) and sharp repaired theorems in `namespace Papers.arxiv_2209_00712`.

---

### 1. Missing dimension assumption $d \ge 2$ in Theorem 3.4 (Section 3, lines 449–452)

- **Source location**: `ls-dim-d.tex`, `arXiv:2209.00712v2`, Section 3, Theorem 3.4 (lines 449–452) and proof (lines 454–509).
- **Mathematical explanation**: Theorem 3.4 states that for $\alpha = p_1 + \cdots + p_{d-1}$, all $p_i > 0$, $p_d \ge 2$, $k = \lfloor (p_d - 2) / (\alpha + 1) \rfloor$, and $p_d \ge \alpha^2 - \alpha$, one has $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) = k + 3$, without explicitly stating $d \ge 2$. When $d = 1$, the empty sum gives $\alpha = 0$ and $k = p_1 - 2$, so $T_{p_1} = \mathrm{conv}\{e_1, e_2, (p_1, 1)\} \subset \mathbb{R}^2$. Under the unimodular affine map $L(x_1, x_2) = (x_1, 1 - x_2)$, the vertices map to $(1, 1)$, $(0, 0)$, and $(p_1, 0)$, all lying inside $p_1 \Delta$ (for $p_1 \ge 2$), while the edge $[e_2, (p_1, 1)]$ has lattice length $\gcd(p_1) = p_1$, forcing $\mathrm{ls}_\Delta(T_{p_1}) = p_1 = k + 2 \neq k + 3$. Explicitly, at $d = 1$ with $p = [2]$, all stated hypotheses hold ($p_1 = 2 > 0$, $p_1 \ge 2$, $\alpha = 0$, $p_1 = 2 \ge \alpha^2 - \alpha = 0$, and $k = 0$), yielding $k + 3 = 3$, whereas $\mathrm{ls}_\Delta(T_2) = 2$. Adjoining the hypothesis $d \ge 2$ repairs Theorem 3.4 (note that Theorem 3.5 remains valid for $d = 1$ as well).
- **Lean 4 counterexample** (`Papers/arxiv_2209_00712/ErrataAndWitnesses.lean`):
  - `Papers.arxiv_2209_00712.erratum_main1_dim_one` (using `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_finOne`, which establishes $\mathrm{ls}_\Delta(T_{p_1}) = p_1$ for all $p_1 \ge 2$).
- **Sharp repaired theorem** (`Papers/arxiv_2209_00712/Main.lean`):
  - `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_eq` (with explicit hypothesis `hd : 2 ≤ d`).

---

### 2. Missing $p \neq 0$ hypothesis in the introductory width-one and emptiness claims (Section 1, lines 285–286)

- **Source location**: `ls-dim-d.tex`, `arXiv:2209.00712v2`, Section 1 (Introduction), lines 285–286 (*"where $p_1, \dots, p_d$ are nonnegative integers ... Each such $T_{p_1\dots p_d}$ has lattice width one. Also, it is empty if and only if $\gcd(p_1, \dots, p_d) = 1$."*).
- **Mathematical explanation**: Because only $p_i \ge 0$ is assumed (not $p \neq 0$), taking $p = (0, \dots, 0)$ causes the apex $(0, \dots, 0, 1)$ to coincide with $e_{d+1}$. Thus $T_{0 \dots 0} = \mathrm{conv}\{e_1, \dots, e_{d+1}\}$ lies inside the hyperplane $\sum_{i=1}^{d+1} x_i = 1$, giving $\mathrm{w}_{(1,\dots,1)}(T_{0 \dots 0}) = 0$ and hence lattice width $\mathrm{w}(T_{0 \dots 0}) = 0 \neq 1$. Moreover, $T_{0 \dots 0}$ is an empty lattice simplex (its only lattice points are its vertices $e_1, \dots, e_{d+1}$), even though $\gcd(0, \dots, 0) = 0 \neq 1$. This holds in every dimension $d$ (for instance $d = 2$ with $p = (0, 0)$ in $\mathbb{R}^3$). Requiring $p \neq 0$ makes both claims true for every $d$ and every $p \in \mathbb{N}^d \setminus \{0\}$.
- **Lean 4 counterexamples** (`Papers/arxiv_2209_00712/ErrataAndWitnesses.lean`):
  - `Papers.arxiv_2209_00712.erratum_intro_latticeWidth_zero` (for every $d \in \mathbb{N}$)
  - `Papers.arxiv_2209_00712.erratum_intro_emptiness_zero` (for every $d \in \mathbb{N}$)
- **Sharp repaired theorems** (`Papers/arxiv_2209_00712/SimplexGeometry.lean`):
  - `Papers.arxiv_2209_00712.latticeWidth_simplexT_eq_one` (with explicit hypothesis `hp : p ≠ 0`, plus `Papers.arxiv_2209_00712.latticeWidth_simplexT_zero` for $p = 0$)
  - `Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_iff` (with explicit hypothesis `hp : p ≠ 0`, plus `Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_zero` for $p = 0$)

---

### Minor Typographical Notes (Not Affecting Formalized Statements)

The following minor typographical slips appear in `ls-dim-d.tex` (`arXiv:2209.00712v2`) without affecting the intended mathematical statements:

- **Integer vs. real vector notation in Lemmas 3.2 and 3.3 (lines 407, 430)**: Both lemmas print $h = (a_1, \dots, a_{d+1}) \in \mathbb{R}^{d+1}$ (as a primitive vector), whereas Section 1 (lines 197–201) defines directional width $\mathrm{w}_h(P)$ for integer vectors $h \in \mathbb{Z}^{d+1}$. Lean formalizes `h : Fin (d + 1) → ℤ` (and omits the unused primitivity hypothesis).
- **Ambient dimension typo in the proof of Theorem 3.5 (line 523)**: Writes $L \colon \mathbb{R}^d \to \mathbb{R}^d$ in place of $\mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$ before $[0, k+1]^{d+1}$.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2209_00712/Defs.lean` | 422 |
| `Papers/arxiv_2209_00712/IntroLemmas.lean` | 137 |
| `Papers/arxiv_2209_00712/SimplexGeometry.lean` | 692 |
| `Papers/arxiv_2209_00712/LowerBoundLemmas.lean` | 530 |
| `Papers/arxiv_2209_00712/UpperBound.lean` | 731 |
| `Papers/arxiv_2209_00712/Main.lean` | 610 |
| `Papers/arxiv_2209_00712/ErrataAndWitnesses.lean` | 280 |
| `Papers/arxiv_2209_00712.lean` | 165 |
| **Total (`Papers/arxiv_2209_00712*`)** | **3,567** |
