# Formalization of `arXiv:2208.10080` — *w-Invexity and Optimality Problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *w-Invexity and Optimality Problem*
- **Authors**: Musavvir Ali, Ehtesham Akhter
- **Source**: [arXiv:2208.10080v1](https://arxiv.org/abs/2208.10080) (dated `2022-08-22`,
  `main.tex`)
- **Root umbrella**: `Papers.arxiv_2208_10080` (`Papers/arxiv_2208_10080.lean`)
- **Dependencies**: `Mathlib`, `PaperLib.Analysis.Convex.Preinvex`, and
  `PaperLib.Optimization.NonlinearProgramming.SecondOrder`
- **Axiom & Scope Status**: `0` errors, `0` warnings, `0` `sorry`s, formalized completely under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All compiled definitions,
  remarks, examples, and theorems of `main.tex` are covered; five
  compiled-source statement discrepancies (Remark 3.2; Examples 3.5 & 3.7; Theorems 3.13 & 3.14;
  Definition 3.19, Theorems 3.20 & 3.21; Theorem 3.22) are paired with compiling Lean
  counterexamples and sharp repaired theorems documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *w-Invexity and Optimality Problem*
- **Author(s)**: Musavvir Ali, Ehtesham Akhter
- **Source**: [https://arxiv.org/abs/2208.10080](https://arxiv.org/abs/2208.10080) (`arXiv:2208.10080`,
  publication date `2022-08-22`)
- **Copyright**: Copyright © 2022 Musavvir Ali, Ehtesham Akhter (retained by the original authors
  under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without
  warranties and subject to its disclaimer of warranties and limitation of liability (Section 5
  of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2208_10080.lean` and
  `Papers/arxiv_2208_10080/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a
  modified, adapted work generated autonomously by AI from the source preprint: informal
  definitions, examples, and theorems were translated into Lean 4 declarations with
  machine-checked proofs (with formalization notes and statement discrepancies recorded in
  [Formalization Notes](#formalization-notes)). Original paper source files are not redistributed in these Lean
  modules. Nothing in this formalization implies endorsement by, or affiliation with, the original
  authors or copyright holders.

## Build

```bash
lake build
```

## Mathematical Overview

1. **Generalized Preinvexity, $w$-Invexity, and Convexity Bridges (`Defs.lean`)**:
   - Reuses `IsInvex` and `IsPreinvexOn` from `PaperLib.Analysis.Convex.Preinvex`, defining
     Section 2 generalized preinvexity (`IsPrequasiInvexOn`, `IsStrictPrequasiInvexOn`,
     `IsSemistrictPrequasiInvexOn`), Section 3 $w$-invex sets (`IsWInvexAt`, `IsWInvex`) and
     function classes (`IsWPreinvexOn`, `IsWStrictPreinvexOn`, `IsWPrequasiInvexOn`,
     `IsWStrictPrequasiInvexOn`, `IsWSemistrictPrequasiInvexOn`, repaired `IsWPrePseudoinvexOn`,
     and literal `IsWPrePseudoinvexLiteralOn`), and set constructions (`epigraphOn`, `sublevelSet`,
     `ineqFeasibleSet`) over general real modules `E`.
   - Ships exact $w = \mathrm{id}$ bridges (`isWInvex_id_iff_isInvex`,
     `isWPreinvexOn_id_iff_isPreinvexOn`, `isWPrequasiInvexOn_id_iff_isPrequasiInvexOn`) and
     exact $w = \mathrm{id}, \eta(z_1, z_2) = z_1 - z_2$ equivalences with Mathlib's `Convex`,
     `ConvexOn`, and `QuasiconvexOn`.
2. **Examples, Separations, and Repairs (`Examples.lean`)**:
   - Formalizes Examples 3.2, 3.4, 3.6, and 3.8 alongside Euclidean lifts to
     `EuclideanSpace ℝ (Fin n)`.
   - Proves strict inclusions and separations for Remarks 3.1–3.4 (including a continuous
     $w$-preinvex function that is not preinvex for *any* bifunction $\eta'$), refutes the
     unconditional statement of Remark 3.2 (with sharp boundary and continuity repairs) and the
     $+6$ sign error in Examples 3.5 and 3.7 (with repaired affine and non-constant witnesses).
3. **Characterizations, Minimizer Sets, and Closure Rules (`Properties.lean`)**:
   - Proves Remark 3.3 (`IsWPreinvexOn.isWPrequasiInvexOn`), Theorem 3.9 (epigraph
     characterization `isWPreinvexOn_iff_isWInvex_epigraphOn`), Theorem 3.10
     (`IsWPreinvexOn.isWInvex_sublevelSet`), Theorem 3.11
     (`isWPrequasiInvexOn_iff_isWInvex_sublevelSet`), and Theorem 3.12 (`IsGLB`-guarded
     `w`-invexity and subsingleton/uniqueness of minimizer sets).
   - Proves Theorems 3.15–3.18 (scaling, sums, finite positive linear combinations, and convex
     monotone composition), Theorem 3.23 (monotone composition of $w$-prequasi-invex functions),
     and Theorem 3.20 (`IsWPreinvexOn.isWPrePseudoinvexOn` alongside literal-basepoint
     counterexamples).
4. **Local-to-Global Extrema, Problem (4.1), and 2D Witnesses (`ExtremaAndOptimality.lean`)**:
   - Uses `Optimization.IsStrictLocalMinOn` from
     `PaperLib.Optimization.NonlinearProgramming.SecondOrder`; documents and resolves the
     missing fixed-point condition $w(z_2) = z_2$ (and $\eta$-nonvanishing for strict global
     minimality) in Theorems 3.13, 3.14, 3.21, and 3.22 with compiling counterexamples on `ℝ` and
     `EuclideanSpace ℝ (Fin n)` and sharp repaired theorems.
   - Chains Theorem 3.10 and intersection closure to establish $w$-invexity of `ineqFeasibleSet g`
     for Problem (4.1) (`isWInvex_ineqFeasibleSet_of_isWPreinvexOn`), proves Theorems 4.1–4.3 on
     uniqueness and $w$-invexity/singleton structure of optimal sets, and provides concrete
     `EuclideanSpace ℝ (Fin 2)` non-identity witnesses (`problem41_strict_fin2_witness`,
     `repaired_localToGlobal_nonId_fin2_witness`).

## Source-to-Lean Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2208_10080`.

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2, Defs. 2.1–2.2 (lines 75–80) | `Defs.lean` | Reused from `PaperLib.Analysis.Convex.Preinvex` (`IsInvex`, `IsPreinvexOn`) |
| Sec. 2, Defs. 2.3–2.5 (lines 81–91) | `Defs.lean` | `IsPrequasiInvexOn`, `IsStrictPrequasiInvexOn`, `IsSemistrictPrequasiInvexOn` |
| Sec. 3, Defs. 3.1 & 3.3 (lines 93–95, 102–114) | `Defs.lean` | `IsWInvexAt`, `IsWInvex`, `IsWPreinvexOn`, `IsWStrictPreinvexOn`, `IsWPrequasiInvexOn`, `IsWStrictPrequasiInvexOn`, `IsWSemistrictPrequasiInvexOn` |
| Sec. 3, Remark 3.1 & Ex. 3.2 (lines 96–101) | `Defs.lean`, `Examples.lean` | `isWInvex_id_of_isInvex`, `isWInvex_example32`, `not_isInvex_example32`, `isWInvex_example32_euclidean` |
| Sec. 3, Remark 3.2 (lines 115–117) | `Examples.lean` | `exists_isWStrictPreinvexOn_not_isWPreinvexOn`, `IsWStrictPreinvexOn.isWPreinvexOn_of_boundary`, `IsWStrictPreinvexOn.isWPreinvexOn_of_continuous`, `exists_isWPreinvexOn_not_isWStrictPreinvexOn` |
| Sec. 3, Remark 3.3 (lines 118–120) | `Properties.lean`, `Examples.lean` | `IsWPreinvexOn.isWPrequasiInvexOn`, `exists_isWPrequasiInvexOn_not_isWPreinvexOn` |
| Sec. 3, Remark 3.4 (lines 121–123) | `Defs.lean`, `Examples.lean` | `isWPreinvexOn_id_of_isPreinvexOn`, `exists_isWPreinvexOn_not_isPreinvexOn_same_eta`, `exists_isWPreinvexOn_not_isPreinvexOn_any_eta` |
| Sec. 3, Ex. 3.4 (lines 124–130) | `Examples.lean` | `example34H`, `example34W`, `example34Eta`, `isWPreinvexOn_example34` |
| Sec. 3, Exs. 3.5 & 3.7 (lines 131–137, 143–150) | `Examples.lean` | `not_isWPreinvexOn_example35`, `not_isWStrictPreinvexOn_example35`, `not_isPreinvexOn_example35`, `isWPreinvexOn_example35_repaired`, `example37Repaired_witness` |
| Sec. 3, Ex. 3.6 (lines 138–142) | `Examples.lean` | `example36H`, `isWPrequasiInvexOn_example36`, `not_isWPreinvexOn_example36` |
| Sec. 3, Ex. 3.8 (lines 151–159) | `Examples.lean` | `example38H`, `isWInvex_example38`, `isWPrequasiInvexOn_example38` |
| Sec. 3, Thm. 3.9 (lines 160–176) | `Properties.lean` | `isWPreinvexOn_iff_isWInvex_epigraphOn`, `epigraphOn_nonempty_iff` |
| Sec. 3, Thm. 3.10 (lines 177–188) | `Properties.lean` | `IsWPreinvexOn.isWInvex_sublevelSet` |
| Sec. 3, Thm. 3.11 (lines 189–196) | `Properties.lean` | `isWPrequasiInvexOn_iff_isWInvex_sublevelSet`, `isWPrequasiInvexOn_iff_isWInvex_and_sublevelSet` |
| Sec. 3, Thm. 3.12 (lines 197–215) | `Properties.lean` | `IsWPreinvexOn.isWInvex_argminSet`, `IsWStrictPreinvexOn.subsingleton_argminSet`, `IsWStrictPreinvexOn.existsUnique_argminSet` |
| Sec. 3, Thms. 3.13 & 3.14 (lines 216–233) | `ExtremaAndOptimality.lean` | `exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean`, `IsWPreinvexOn.isMinOn_of_isLocalMinOn_of_fixed`, `exists_isPreinvexOn_isStrictLocalMinOn_not_strictGlobalMin`, `IsWPreinvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed` |
| Sec. 3, Thms. 3.15–3.18 (lines 235–265) | `Properties.lean` | `IsWPreinvexOn.smul_pos`, `IsWPreinvexOn.add`, `isWPreinvexOn_fin_sum`, `IsWPreinvexOn.comp_convexOn_monotone` |
| Sec. 3, Def. 3.19 & Thm. 3.20 (lines 266–280) | `Defs.lean`, `Properties.lean` | `IsWPrePseudoinvexOn`, `IsWPrePseudoinvexLiteralOn`, `IsWPreinvexOn.isWPrePseudoinvexOn`, `exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn` |
| Sec. 3, Thm. 3.21 (lines 281–286) | `ExtremaAndOptimality.lean` | `exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn_euclidean`, `exists_isWPrePseudoinvexLiteralOn_isLocalMinOn_not_isMinOn`, `IsWPrePseudoinvexOn.isMinOn_of_isLocalMinOn_of_fixed` |
| Sec. 3, Thm. 3.22 (lines 287–291) | `ExtremaAndOptimality.lean` | `exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn_euclidean`, `IsWPrequasiInvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed` |
| Sec. 3, Thm. 3.23 (lines 292–303) | `Properties.lean` | `IsWPrequasiInvexOn.comp_monotoneOn`, `IsWPrequasiInvexOn.comp_monotone` |
| Sec. 4, Problem (4.1) & Thm. 4.1 (lines 304–325) | `ExtremaAndOptimality.lean` | `isWInvex_ineqFeasibleSet_of_isWPreinvexOn`, `IsWStrictPreinvexOn.unique_globalMin`, `IsWStrictPreinvexOn.existsUnique_globalMin_ineqFeasibleSet`, `problem41_strict_fin2_witness` |
| Sec. 4, Thms. 4.2 & 4.3 (lines 326–341) | `ExtremaAndOptimality.lean` | `IsWPrequasiInvexOn.isWInvex_optimalSet`, `IsWStrictPrequasiInvexOn.subsingleton_optimalSet`, `IsWStrictPrequasiInvexOn.exists_singleton_optimalSet`, `isWInvex_optimalSet_ineqFeasibleSet`, `exists_singleton_optimalSet_ineqFeasibleSet` |

## Formalization Notes

Five compiled-source statement discrepancies are documented with compiling Lean counterexamples and
repaired theorems in [Formalization Notes](#formalization-notes).

This file records the mathematical statement discrepancies found while formalizing
`main.tex` (*w-Invexity and Optimality Problem*, Musavvir Ali and
Ehtesham Akhter, `arXiv:2208.10080`, dated `2022-08-22`). Each entry cites the exact compiled
source lines, explains the discrepancy, identifies compiling Lean 4 counterexamples on genuine
real and Euclidean carriers, and points to the repaired theorems proved in the formalization.

---

### 1. Boundary and diagonal cases in Remark 3.2 (Section 3, lines 115–117)

1. **Source location**: `main.tex`, Section 3, Remark 3.2
   (lines 115–117).
2. **Discrepancy explanation**: Remark 3.2 asserts unconditionally that every $w$-strictly preinvex
   function is $w$-preinvex. By Definition 3.3(ii) (line 110), $w$-strict preinvexity only
   constrains pairs $z_1 \ne z_2$ and parameters $\delta \in (0, 1)$, whereas Definition 3.3(i)
   (lines 107–109) requires the weak inequality for all $z_1, z_2 \in X$ (including $z_1 = z_2$)
   and all $\delta \in [0, 1]$ (including $\delta = 0$ and $\delta = 1$). Unlike ordinary strict
   convexity (where $w = \mathrm{id}$ and $\eta(z_1, z_2) = z_1 - z_2$ make the boundary and
   diagonal cases $h(z) \le h(z)$ tautological), a general bifunction $\eta$ can jump on the
   diagonal $z_1 = z_2$ even when $w = \mathrm{id}$ and $h$ is continuous (for example, $h(z) =
   \lVert z \rVert^2$, $w = \mathrm{id}$, and $\eta(z_1, z_2) = e_0$ when $z_1 = z_2$ and
   $z_1 - z_2$ otherwise, where at $z_1 = z_2 = 0$ and $\delta = 1$ we obtain $h(e_0) = 1 > 0$).
   Remark 3.2 also cites Example `(3.7)` for the non-converse, which fails to be $w$-preinvex
   (see Item 2 below).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2208_10080/Examples.lean`):
   - `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn` (on `ℝ`)
   - `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn_euclidean` (on
     `EuclideanSpace ℝ (Fin n)` for `[NeZero n]`)
4. **Repaired statements** (`Papers/arxiv_2208_10080/Examples.lean`):
   - `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_boundary` (adds the explicit $\delta = 0$,
     $\delta = 1$, and $z_1 = z_2$ inequalities)
   - `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous_of_isOpen` and
     `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous` (recovers $w$-preinvexity under
     continuity of $h$ and $\eta$ on open subsets of nontrivial real normed spaces or `Set.univ`)
   - `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn` and
     `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn_euclidean` (valid non-converse
     witnesses).

---

### 2. Sign discrepancy in Examples 3.5 and 3.7 (Section 3, lines 131–137 & 143–150)

1. **Source location**: `main.tex`, Section 3, Example 3.5
   (lines 131–137) and Example 3.7 (lines 143–150).
2. **Discrepancy explanation**: Both examples take $h(z_1) = z_1 + k$, $w(z_2) = z_2 + 6$, and
   $\eta(z_1, z_2) = z_1 - z_2 + 6$ on $\mathbb{R}$, and claim that $h$ is $w$-preinvex with respect
   to $\eta$ and $w$ (while failing $w$-strict preinvexity and preinvexity with respect to $\eta$).
   Direct substitution gives
   $$w(z_2) + \delta \eta(z_1, w(z_2)) = (z_2 + 6) + \delta\bigl(z_1 - (z_2 + 6) + 6\bigr)
     = \delta z_1 + (1 - \delta) z_2 + 6,$$
   so
   $$h\bigl(w(z_2) + \delta \eta(z_1, w(z_2))\bigr) = \delta h(z_1) + (1 - \delta) h(z_2) + 6
     > \delta h(z_1) + (1 - \delta) h(z_2)$$
   for every $z_1, z_2 \in \mathbb{R}$ and every $\delta \in [0, 1]$. Hence $h$ is not
   $w$-preinvex with respect to $w$ and $\eta$ (nor is it $w$-strictly preinvex or preinvex with
   respect to $\eta$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2208_10080/Examples.lean`):
   - `Papers.arxiv_2208_10080.not_isWPreinvexOn_example35` (disproving $w$-preinvexity for every `k : ℝ`)
   - `Papers.arxiv_2208_10080.not_isWStrictPreinvexOn_example35` and `Papers.arxiv_2208_10080.not_isPreinvexOn_example35`
     (confirming failure of $w$-strict preinvexity and preinvexity).
4. **Repaired statements** (`Papers/arxiv_2208_10080/Examples.lean`):
   - `Papers.arxiv_2208_10080.isWPreinvexOn_example35_repaired` (affine $w$-preinvex witness with
     $w(z) = z - 6$ and $\eta(z_1, z_2) = z_1 - z_2 - 6$)
   - `Papers.arxiv_2208_10080.example37Repaired_witness` (non-constant continuous witness $h(z) =
     \max(0, \lvert z \rvert - 1)$, $w(z) = 0$, $\eta(z_1, z_2) = z_1 - 2 z_2$ that is
     $w$-preinvex while failing both $w$-strict preinvexity and preinvexity w.r.t. $\eta$).

---

### 3. Missing fixed-point and non-vanishing hypotheses in Theorems 3.13 and 3.14 (Section 3, lines 216–233)

1. **Source location**: `main.tex`, Section 3, Theorem 3.13
   (lines 216–227) and Theorem 3.14 (lines 228–233).
2. **Discrepancy explanation**:
   - **Theorem 3.13**: Asserts that any local minimum point $z_2 \in X$ of a $w$-preinvex function
     $h : X \to \mathbb{R}$ is a global minimum point. Line 226 claims that
     $w(z_2) + \delta \eta(z_1, w(z_2))$ lies in $X \cap N$ for small $\delta \in [0, \epsilon)$,
     where $N$ is a neighborhood of $z_2$. However, as $\delta \to 0^+$, the curve
     $w(z_2) + \delta \eta(z_1, w(z_2))$ converges to $w(z_2)$ rather than $z_2$, so it enters $N$
     only under the additional hypothesis $w(z_2) = z_2$. Without $w(z_2) = z_2$, taking
     $w \equiv 0$, $\eta \equiv 0$, and $h(z) = \min\bigl(\lVert z \rVert^2, \lVert z - 2 e_0
     \rVert^2 + 1\bigr)$ on $\mathbb{R}^n$ makes $h$ continuous and $w$-preinvex with a strict
     local minimum at $z_2 = 2 e_0$ ($h(2 e_0) = 1$) that is not a global minimum ($h(0) = 0$).
   - **Theorem 3.14**: Asserts that any strict local minimum point of a $w$-preinvex function is a
     strict global minimum point, citing the proof of Theorem 3.13. This fails for two reasons:
     (i) without $w(z_2) = z_2$, a strict local minimizer need not even be a weak global minimizer
     (same two-bump counterexample), and (ii) even when $w = \mathrm{id}$ (so $w(z_2) = z_2$ holds
     automatically), a strict local minimizer need not be a strict global minimizer if
     $\eta(z_1, w(z_2))$ can vanish for $z_1 \ne w(z_2)$ (witnessed by $h(x) = \min(x^2, (x - 2)^2)$
     with $w = \mathrm{id}$ and piecewise $\eta$, where $0$ and $2$ are both strict local and weak
     global minima).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn` and
     `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean` (Theorem 3.13)
   - `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn`,
     `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn_euclidean`, and
     `Papers.arxiv_2208_10080.exists_isPreinvexOn_isStrictLocalMinOn_not_strictGlobalMin` (Theorem 3.14).
4. **Repaired statements** (`Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isLocalMinOn_of_fixed` (Theorem 3.13 assuming
     $w(z_2) = z_2$)
   - `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isStrictLocalMinOn_of_fixed` (Theorem 3.14a: weak
     global minimality under $w(z_2) = z_2$)
   - `Papers.arxiv_2208_10080.IsWPreinvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed` (Theorem 3.14b:
     strict global minimality under $w(z_2) = z_2$ and $\eta(z_1, w(z_2)) \ne 0$ for
     $z_1 \in X \setminus \{w(z_2)\}$).

---

### 4. Basepoint discrepancy in Definition 3.19 and Theorems 3.20–3.21 (Section 3, lines 266–286)

1. **Source location**: `main.tex`, Section 3, Definition 3.19
   (lines 266–268), Theorem 3.20 (lines 269–280), and Theorem 3.21 (lines 281–286).
2. **Discrepancy explanation**:
   - Definition 3.19 (line 267) writes $h\bigl(z_2 + \delta \eta(z_1, w(z_2))\bigr) \le h(z_2) +
     \delta(\delta - 1)b(z_1, z_2)$, omitting $w$ on the first $z_2$. In contrast, the proof of
     Theorem 3.20 (lines 274–279) evaluates $h$ at $w(z_2) + \delta \eta(z_1, w(z_2))$, and the
     proof of Theorem 3.21 (line 285) writes $z_2$ in the first displayed inequality and $w(z_2)$
     immediately afterwards.
   - Under the literal Definition 3.19 basepoint $z_2 + \delta \eta(z_1, w(z_2))$, Theorem 3.20 fails
     even for the affine $w$-preinvex function of Example 3.4 ($h(z) = z$, $w(z) = z - 7$,
     $\eta(z_1, z_2) = z_1 - z_2 - 6$, where $z_2 + \delta \eta(z_1, w(z_2)) = z_2 + \delta(z_1 - z_2 + 1)$
     equals $\tfrac{3}{4}$ at $z_1 = 0, z_2 = \tfrac{1}{2}, \delta = \tfrac{1}{2}$ while the RHS is
     strictly less than $\tfrac{1}{2}$). Likewise, on a proper $w$-invex subset such as $[0, \infty)$,
     $z_2 + \delta \eta(z_1, w(z_2))$ need not remain in $X$, so literal Theorem 3.21 also fails.
   - Under the intended basepoint $w(z_2) + \delta \eta(z_1, w(z_2))$, Theorem 3.20 holds, while
     Theorem 3.21 again requires $w(z_2) = z_2$ for the curve $w(z_2) + \delta \eta(z_1, w(z_2))$
     to enter a neighborhood of $z_2$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2208_10080/Properties.lean` and
   `Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn` and
     `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWPrePseudoinvexLiteralOn_euclidean` (literal
     Theorem 3.20)
   - `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexLiteralOn_isLocalMinOn_not_isMinOn` (literal
     Theorem 3.21 on `Set.Ici (0 : ℝ)`)
   - `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn` and
     `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn_euclidean` (intended
     Definition 3.19 without $w(z_2) = z_2$).
4. **Repaired statements** (`Papers/arxiv_2208_10080/Properties.lean` and
   `Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.IsWPreinvexOn.isWPrePseudoinvexOn` (Theorem 3.20 using `IsWPrePseudoinvexOn`)
   - `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn.isMinOn_of_isLocalMinOn_of_fixed` (Theorem 3.21 assuming
     `IsWPrePseudoinvexOn` and $w(z_2) = z_2$).

---

### 5. Missing fixed-point hypothesis in Theorem 3.22 (Section 3, lines 287–291)

1. **Source location**: `main.tex`, Section 3, Theorem 3.22
   (lines 287–291).
2. **Discrepancy explanation**: Theorem 3.22 assumes $\eta(z_1, w(z_2)) \ne 0$ whenever
   $z_1 \ne w(z_2)$ and $w$-prequasi-invexity of $h$ on $X$, and concludes that any strict local
   minimum point is a strict global minimum point. Without $w(z_2) = z_2$, the proof's step
   evaluating $h$ at $z_2 + \delta \eta(z, w(z_2))$ (line 290) does not follow from
   $w$-prequasi-invexity, which constrains $w(z_2) + \delta \eta(z, w(z_2)) \to w(z_2)$. Taking
   $w(z) = 10 e_0$, $\eta(z_1, z_2) = 10 e_0$ (so $\eta(z_1, w(z_2)) \ne 0$ identically), and
   $h(z) = \max\bigl(-1, \min(\lVert z \rVert^2, 5 - \lVert z \rVert)\bigr)$ on $\mathbb{R}^n$
   yields a continuous $w$-prequasi-invex function with a strict local minimum at $z_2 = 0$
   ($h(0) = 0$) that is not a global minimum ($h(10 e_0) = -1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn` (on `ℝ`)
   - `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn_euclidean`
     (on `EuclideanSpace ℝ (Fin n)` for `[NeZero n]`).
4. **Repaired statement** (`Papers/arxiv_2208_10080/ExtremaAndOptimality.lean`):
   - `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed` (assuming
     $w(z_2) = z_2$ alongside $\eta(z_1, w(z_2)) \ne 0$ for $z_1 \in X \setminus \{w(z_2)\}$).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2208_10080/Defs.lean` | 878 |
| `Papers/arxiv_2208_10080/Examples.lean` | 972 |
| `Papers/arxiv_2208_10080/Properties.lean` | 478 |
| `Papers/arxiv_2208_10080/ExtremaAndOptimality.lean` | 973 |
