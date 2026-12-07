# Hadamard Inverse Function Theorem Proved by Variational Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milen Ivanov and Nadia Zlateva, *Hadamard Inverse Function Theorem Proved by Variational Analysis* (`arXiv:2202.09327v1`, submitted 2022-02-18; Serdica Math. J. 49 (2023), 97–106, DOI `10.55630/serdica.2023.49.97-106`).

## Source & Attribution

- **Title**: *Hadamard Inverse Function Theorem Proved by Variational Analysis*
- **Author(s)**: Milen Ivanov, Nadia Zlateva
- **Copyright**: Copyright © 2022 Milen Ivanov, Nadia Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09327v1 (`arXiv:2202.09327v1`, submitted 2022-02-18); DOI: https://doi.org/10.55630/serdica.2023.49.97-106; Published (math.FA, DOI 10.55630/serdica.2023.49.97-106)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, and lemma in `main.tex` is formalized in `namespace Papers.arxiv_2202_09327` on Mathlib's Banach space, Fréchet calculus, bounded continuous function, and extended-nonnegative real carriers, and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2202_09327.lean`: Root module re-exporting all formalization components.
- `Papers/arxiv_2202_09327/Preliminaries.lean`: Section 2 preliminaries:
  - `classical_inverse_function`: classical local $C^1$ inverse function theorem around a point with invertible Fréchet derivative.
  - `uniform_taylor_on_compact`: uniform first-order $o(t)$ Taylor remainder bound for $C^1$ maps on compact base sets and bounded directions.
  - `continuousAt_ringInverse_operator`: norm-to-norm continuity of bounded linear operator inversion near an invertible operator.
  - `ekeland_temam_iteration`: existence of a zero of a lower semicontinuous extended-nonnegative functional admitting strict linear-rate descent steps.
- `Papers/arxiv_2202_09327/RightInverse.lean`: Section 3 Ekeland–Séré variational construction:
  - `exists_continuous_rightInverse_on_compact`: existence of a continuous right inverse on any compact subset $K \subseteq X$ when $\|[f'(x)]^{-1}\| \le M$ globally.
  - `exists_continuous_rightInverse_on_compact_zero`: pointed right inverse satisfying $g(0) = 0$ when $f(0) = 0 \in K$.
- `Papers/arxiv_2202_09327/Hadamard.lean`: Sections 1 and 4 main theorem:
  - `surjective_of_uniformly_bounded_inv_fderiv`: global surjectivity from singleton compact right inverses.
  - `injective_of_uniformly_bounded_inv_fderiv`: global injectivity from pointed compact right inverses on segments $f([0, a])$ and local uniqueness.
  - `hadamard_inverse_function_theorem` and `hadamardHomeomorph`: global $C^1$ invertibility of $f : X \to X$ and formula $g'(f(x)) = [f'(x)]^{-1}$.

## Formalization Notes

All six theorem-like statements in `main.tex` (Theorems 1–2, Lemmas 1–3, and Proposition 1) are formalized faithfully with no divergences from the source claims. Two helper lemmas are stated in natural generality: `continuousAt_ringInverse_operator` (Lemma 2) allows an arbitrary `[TopologicalSpace T]` parameter space, and `ekeland_temam_iteration` (Lemma 3) requires only `[NormedAddCommGroup X] [CompleteSpace X]` and encodes the extended-nonnegative functional $\mu : X \to \mathbb{R}_{\ge 0}^\infty$ using `ℝ≥0∞`.
