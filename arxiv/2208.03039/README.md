# Orthogonality Graphs of Matrices over Commutative Rings (`arXiv:2208.03039`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of O. G. Styrt, *"Orthogonality graphs of matrices over commutative rings"*.

## Source & Attribution

- **Title:** Orthogonality graphs of matrices over commutative rings
- **Author:** O. G. Styrt
- **Copyright:** Copyright © 2022 O. G. Styrt (retained under CC BY 4.0)
- **Source:** [arXiv:2208.03039v2](https://arxiv.org/abs/2208.03039) (`arXiv:2208.03039`, dated 2022-08-05; staged source in the source archive)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work is provided under CC BY 4.0 without warranties (see Section 5 of CC BY 4.0 at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice:** This directory (`Papers/arxiv_2208_03039.lean`, `Papers/arxiv_2208_03039/*.lean`, and `README.md`) is an AI-generated formalization adapted from the source preprint, translating and formally proving its mathematical definitions, lemmas, and theorems in Lean 4.
- **Non-Endorsement Notice:** No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

This is a full formalization of all definitions, lemmas, propositions, corollaries, remarks, and main theorems in the compiled source `main.tex`, with all declarations isolated inside `namespace Papers.arxiv_2208_03039`.

- Algebraic orthogonality `x * y = 0 ∧ y * x = 0` and loopless undirected graphs `SimpleGraph` follow Mathlib conventions and match all distance, diameter, and radius quantities of the paper.
- Routine standing hypotheses (`[Nontrivial R]` when formulating `Z_R ≠ {0}`, and `1 < n` for matrix rings `Matrix (Fin n) (Fin n) R`) are stated explicitly in theorem signatures.
- The commutative zero-divisor graph connectivity and diameter bound (`diam O(R) ≤ 3`) cited from Anderson–Livingston are bridged from `PaperLib.Combinatorics.SimpleGraph.ZeroDivisorCycles` via the graph isomorphism `Papers.arxiv_2208_03039.orthogonalityGraphIsoZeroDivisorGraph`.

## Module Structure

| Module | Contents | Source coverage |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_03039/Defs.lean` | Zero-divisor predicates, annihilator ideals, orthogonality graph `O(R)`, scalar vertex embedding, `IdealHasNoZeroDivisors`, `\eqref{radi}` and infinite-diameter path graph remark, and Anderson–Livingston bridge | Section 2; Section 3 setup |
| `Papers/arxiv_2208_03039/MatrixIdealOrthogonal.lean` | Submatrix-maximal adjugate orthogonalization modulo proper ideals, `(cS)^*` annihilator witnesses, five-way zero-divisor equivalence, and two-sidedness of matrix zero-divisors | `Theorem \ref{ide}`, `Corollary \ref{orde}`, `Lemma \ref{eqi}`, unlabelled corollary |
| `Papers/arxiv_2208_03039/Diameter.lean` | Ideal-intersection lemmas, simultaneous scalar orthogonalization, distance `≤ 2/3/4` bounds, connectivity, `diam ≤ 4`, `permSingleUpdate`/`jordanZero` witnesses, and `diam ≥ 3` / `diam > 3` criteria | `Statement \ref{bas}`, `Lemma \ref{fam}`, `Corollary \ref{di24}`, `Lemma \ref{di3}`, `Lemma \ref{ieq}`, `Theorem \ref{dia4}`, `Theorem \ref{dia3}` |
| `Papers/arxiv_2208_03039/MainTheorems.lean` | Criteria `PairwiseOrthogonalTripleCondition` and `RadiusTwoCondition`, full diameter/proximity and radius theorems, plus concrete finite separation rings `ZMod 4`, `ZMod 2 × ZMod 4`, `ZMod 6` | `Theorem \ref{main}`, `Theorem \ref{submain}` (`(1)`–`(3)`), concrete witnesses |
| `Papers/arxiv_2208_03039.lean` | Umbrella export re-exporting all modules | Full paper |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```
