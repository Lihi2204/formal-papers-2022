# Connes Implies Tsirelson: A Simple Proof

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Connes implies Tsirelson: a simple proof*
- **Author(s)**: Alexander Frei
- **Copyright**: Copyright © 2022 Alexander Frei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07940 (`arXiv:2209.07940v1`); arXiv math.OA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, definitions, lemmas, propositions, and theorems of `arXiv:2209.07940` (`Connes-Tsirelson.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms:

- **Unconditional results (Sections 1–3)**: The universal player $C^*$-algebras $C^*(X \mid m)$, the tracial matrix ultraproduct $M^\omega = \ell^\infty(M) / c_\omega(M, \mathrm{tr})$, both directions of the tracial characterization of synchronous correlations (Proposition 3.1), the optimal spectral-projection $L^2$-bound $\|a - 1_{[1/2, 1]}(a)\|_\phi \le 2\|a^2 - a\|_\phi$ with optimality at $\frac{1}{2} \cdot 1$ (Lemma 3.3), and the Kim–Paulsen–Schafhauser projection and representation lifting theorem from $M^\omega$ to $\ell^\infty(M)$ for both non-unital and unital representations of $C^*(\mathbb{Z}/m)$ and $C^*(X \mid m)$ (Proposition 3.2) are proved unconditionally under standard Lean axioms.
- **Conditional main theorem (Section 4)**: Theorem 4.1 is proved under standard Lean axioms assuming the explicit hypothesis `hCEP : VonNeumannAlgebra.ConnesEmbeddingProblem`, establishing $C^s_{qc}(X \mid m) \subseteq \overline{C_q(X \mid m) \cap C^s(X \mid m)} = C^s_{qa}(X \mid m) = C^s_{qc}(X \mid m)$ for arbitrary input types $X$ (in particular $X = \mathrm{Fin}\, n$) and $m \ge 1$, together with the contrapositive refutation of `VonNeumannAlgebra.ConnesEmbeddingProblem` from any synchronous separation.

## Overview & Section-to-Module Mapping

| Source Section (`arXiv:2209.07940`) | Mathematical Content | Lean 4 Module(s) |
|:--- |:--- |:--- |
| Section 1 (`Player-algebra.tex`) | Universal PVM algebras $C^*(\mathbb{Z}/m)$ and $C^*(X \mid m)$, universal property, separability, dense generator subalgebra | [PlayerAlgebra.lean](Papers/arxiv_2209_07940/PlayerAlgebra.lean) |
| Section 2 (`Connes-algebra.tex`) | Matrix-sequence algebra $\ell^\infty(M)$, ultrafilter trace $\mathrm{tr}_\omega$, null ideal $c_\omega$, ultraproduct $M^\omega$, block-diagonal embeddings | [MatrixUltraproduct.lean](Papers/arxiv_2209_07940/MatrixUltraproduct.lean) |
| Section 3 (`Ingredients.tex`, Proposition 3.1) | Synchronous correlations $C^s_{qc}$, $C^s_q$, $C^s_{qa}$; tracial-state and finite-dimensional quotient-trace characterizations | [SynchronousTraces.lean](Papers/arxiv_2209_07940/SynchronousTraces.lean), [FiniteTensorTraces.lean](Papers/arxiv_2209_07940/FiniteTensorTraces.lean) |
| Section 3 (`Ingredients.tex`, Lemma 3.3) | Optimal spectral-projection $L^2$-bound $\|a - p(a)\|_\phi \le 2\|a^2 - a\|_\phi$ and optimality at $\frac{1}{2} \cdot 1$ | [SpectralBound.lean](Papers/arxiv_2209_07940/SpectralBound.lean) |
| Section 3 (`Ingredients.tex`, Proposition 3.2) | Lifting positive contractions, orthogonal projections, complete PVMs, and non-unital / unital representations into $\ell^\infty(M)$ | [ProjectionLifting.lean](Papers/arxiv_2209_07940/ProjectionLifting.lean) |
| Section 4 (`Result.tex`, Theorem 4.1) | GNS von Neumann ultraproduct factorization, $C^s_{qc} \subseteq \overline{C^s_q} = C^s_{qa} = C^s_{qc}$ under Connes' Embedding Problem, and CEP refutation | [ConnesTsirelson.lean](Papers/arxiv_2209_07940/ConnesTsirelson.lean) |
| Umbrella & Formalization notes | Top-level module re-exports and formalization notes | [arxiv-2209.07940.lean](Papers/arxiv_2209_07940/), [Formalization Notes](#formalization-notes) |

## Formalization Notes

All statements of `arXiv:2209.07940` (Proposition 3.1, Proposition 3.2, Lemma 3.3, and Theorem 4.1) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In `MatrixSeqAlgebra`, matrix dimensions are indexed by `Fin (n + 1)` to avoid degenerate $0 \times 0$ matrix algebras, and nonemptiness of the outcome alphabet $m \ge 1$ is recorded via `[NeZero m]`.
