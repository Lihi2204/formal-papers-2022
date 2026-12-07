# Unrestricted Douglas–Rachford Algorithms for Solving Convex Feasibility Problems in Hilbert Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kay Barshad, Aviv Gibali, and Simeon Reich, *"Unrestricted Douglas-Rachford algorithms for solving convex feasibility problems in Hilbert space"*.

## Formalization Notes

Source: Kay Barshad, Aviv Gibali, and Simeon Reich, *"Unrestricted Douglas-Rachford algorithms for solving convex feasibility problems in Hilbert space"*, `arXiv:2204.00275` (staged source `arXiv051122.tex`).

### 1. Index Range Omission in Theorem `thm3` (i)

- **Source location**: `arXiv051122.tex`, Theorem  (i) (line 567) and proof of Theorem  (lines 834–836).
- **Note**: The printed hypothesis of Theorem `thm3` (i) asks only that $S_n \in \{T_j\}_{j=1}^k$ for $n \in \{1, \dots, j_f\}$ (omitting $n = 0$), and the proof accordingly writes $\bigcap_{n=1}^{j_f} \mathrm{Fix}(S_n) = \bigcap_{i=1}^m C_i$ and $\mathrm{Fix}(Q) = \bigcap_{n=1}^{j_f} \mathrm{Fix}(S_n)$. However, by Lemma , the common fixed-point characterization requires $n = 0$ as well: $\bigcap_{n=0}^{j_f} \mathrm{Fix}(S_n) = \bigcap_{i=1}^m C_i$. Whenever $r > 2$ (so $r - 1 \ge 2$), indices $j \in \{1, \dots, r - 2\}$ satisfy $j = (r - 1) \cdot 0 + j$ and therefore appear in $S_0$ without necessarily appearing in any $S_n$ for $n \ge 1$. Note that Theorem `thm3` (ii) is unaffected as stated, since $Q := S_{j_f} \cdots S_0$ already includes $S_0$.
- **Compiling Lean counterexample**: `UnrestrictedDouglasRachford.thm3_part1_printed_counterexample` in `Papers/arxiv_2204_00275/Errata.lean` constructs an explicit counterexample on $\mathbb{R}$ with $m = 2$, $r = 3$, $M = 1$, $k = 1$, $j_f = 2$, $C_0 = [0, 2]$, $C_1 = [0, 4]$ (nonempty interior intersection $[0, 2]$), $f(0) = f(1) = 0$ and $f(n) = 1$ for $n \ge 2$ (covering $\{0, 1\}$ on $\{1, 2\}$), $T_0 = S_1$, $h \equiv 0$, and initial point $x = 4$. Every standing and local hypothesis of printed Theorem `thm3` (i) is verified, yet $P_n(4) = 4 \notin C_0 \cap C_1$ for all $n \ge 0$, so $(P_n(4))$ has no weak limit in $C_0 \cap C_1$.
- **Sharp amended statement**: Replace $n \in \{1, \dots, j_f\}$ with $n \in \{0, \dots, j_f\}$ (`Set.Icc 0 j_f`), proved in `UnrestrictedDouglasRachford.thm3_part1` (`Papers/arxiv_2204_00275/MainResults.lean`).

## Source & Attribution

- **Title**: Unrestricted Douglas-Rachford algorithms for solving convex feasibility problems in Hilbert space
- **Authors**: Kay Barshad, Aviv Gibali, and Simeon Reich
- **Copyright**: Copyright © 2022 the authors (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2204.00275](https://arxiv.org/abs/2204.00275) (`arXiv:2204.00275v2`; staged source `arXiv051122.tex`, accepted for publication in *Optimization Methods and Software*, November 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2204_00275.lean`, `Papers/arxiv_2204_00275/*.lean`, `Papers/arxiv_2204_00275/README.md`, and the reusable strongly nonexpansive operator modules under `PaperLib/Analysis/StronglyNonexpansive/`) is an AI-generated adaptation of the source preprint, translating its definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All definitions, lemmata, theorems, corollaries, examples, and remarks in Sections 1–5 of `arXiv051122.tex` are formalized with zero `sorry`s.
- **Statement amendment**: Theorem `thm3` (i) in `arXiv051122.tex` (line 567) requires $n \in \{1, \dots, j_f\}$; when $r > 2$, sets visited only at index $n = 0$ may be omitted. `UnrestrictedDouglasRachford.thm3_part1` proves the amended version over $n \in \{0, \dots, j_f\}$, and `Papers/arxiv_2204_00275/Errata.lean` provides a compiling counterexample on $\mathbb{R}$ for the unamended range (see `## Formalization Notes`).

## Notation & Conventions

- Finite index sets $\{1, \dots, m\}$, $\{1, \dots, r\}$, and $\{1, \dots, k\}$ in the paper are indexed in Lean via `Fin m`, `Fin r`, and `Fin k` (0-based), so $C_{m,r}(n)(j) := C_{f((r-1)n + j - 1)}$ becomes `shiftedFamily C f r n j := C (f ((r - 1) * n + j.1))`.
- The surjectivity condition $f(\{1, \dots, j_f\}) = \{1, \dots, m\}$ (`eq:-8`) is kept verbatim as `f '' Set.Icc 1 j_f = Set.univ`.
- Harmless LaTeX index typos in `arXiv051122.tex`—specifically $\bigcap_{i=1}^n C_i$ in place of $\bigcap_{i=1}^m C_i$ in `thm2` and `rem:` (c), $\{T_j\}_{j=0}^k$ in place of $\{T_j\}_{j=1}^k$ on line 564, and $h(n_{k+1}+M+1)$ in place of $h(n_k+M+1)$ on line 757—are normalized to the intended indices.

## Module Structure

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2204_00275.lean](Papers/arxiv_2204_00275/) | Umbrella re-export | Re-exports all modules below |
| [Preliminaries.lean](Papers/arxiv_2204_00275/Preliminaries.lean) | Section 1 (`sec1`) & Section 2 (`sec2`) cited results | `fixedPoints_relaxation_eq`, `firmlyNonexpansive_tfae`, `finComp_relaxedFirmlyNonexpansive`, `finComp_averaged`, `generalizedOpial_weakConvergence`, `opial_weakConvergence`, `fixedPoints_rSetDR_eq_iInter`, `dyeReich_two_weakConvergence`, `dyeReich_quasiPeriodic_weakConvergence` |
| [Algorithm.lean](Papers/arxiv_2204_00275/Algorithm.lean) | Section 2 algorithm defs (`eq:-5`–`eq:-1`) & Section 4 (`lem1`, `lem2`, `Lem 3`, `Lem 4`, `lem 5`) | `shiftedFamily`, `unrestrictedDRStep`, `unrestrictedDRSeq`, `compositeUnrestrictedDR`, `altUnrestrictedDRSeq`, `iInter_eq_iInter_fixedPoints_unrestrictedDRStep`, `fixedPoints_compositeUnrestrictedDR_eq_iInter` |
| [MainResults.lean](Papers/arxiv_2204_00275/MainResults.lean) | Sections 3 & 5 (`thm1`, `thm2`, `thm3`, `rem:` (a)–(d)) & non-vacuity witnesses | `thm1_part1`, `thm1_part2`, `thm1_part2_via_unrestrictedProd`, `thm2_part1`, `thm2_part2`, `thm3_part1`, `thm3_part2`, `cyclicDR_weakConvergence`, `witness_euclideanFinTwo_cyclic_interlaced`, `witness_lpTwo_infiniteDim` |
| [Errata.lean](Papers/arxiv_2204_00275/Errata.lean) | Counterexample to printed `thm3` (i) | `thm3_part1_printed_counterexample` |

Supporting reusable operator theory lives in `PaperLib.Analysis.StronglyNonexpansive` (`Defs`, `Opial`, `DouglasRachford`, `UnrestrictedProduct`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2204_00275'
lake exe module-system PaperLib Papers
```
