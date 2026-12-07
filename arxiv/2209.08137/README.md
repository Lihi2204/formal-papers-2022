# Monetary Utility Functions on $C_b(X)$ Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Freddy Delbaen, *"Monetary Utility Functions on $C_b(X)$ Spaces"* (`arXiv:2209.08137`).

## Source & Attribution

- **Title**: *Monetary Utility Functions on $C_b(X)$ Spaces*
- **Author(s)**: Freddy Delbaen
- **Copyright**: Copyright © 2022 Freddy Delbaen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08137 (`arXiv:2209.08137v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, lemmas, theorems, and examples in `main.tex` (`arXiv:2209.08137`) are formalized inside `namespace Papers.arxiv_2209_08137` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2209_08137.lean`](Papers/arxiv_2209_08137/): Top-level umbrella importing all modules below.
- [`Basic.lean`](Papers/arxiv_2209_08137/Basic.lean): Concave and coherent monetary utility functions on $C_b(X)$, the Fatou property, downward closure of the acceptability set, monotonicity, $1$-Lipschitz continuity, and elementary properties (Section 1, Definition 1, Remark 1, Proposition 1).
- [`Topology.lean`](Papers/arxiv_2209_08137/Topology.lean): Hilbert-cube metrizable compactification $K$ of a Polish space $X$, Stone–Čech remainder decomposition $\beta X \setminus X = \bigcup_n M_n$ into compact $G_\delta$ peak sets, and infimal convolution approximation by Lipschitz functions on $K$ (Section 2, Proposition 2, Corollary 1; Section 4, Lemma 2).
- [`DualityCompact.lean`](Papers/arxiv_2209_08137/DualityCompact.lean): Canonical isometric isomorphism $(X \to_b \mathbb{R}) \simeq C(\beta X, \mathbb{R})$, weak$^*$ compactness and Hahn–Banach separation on $\mathcal{P}(Y)$ and $\mathcal{P}(Y) \times \mathbb{R}$, the cone bipolar theorem on $C(Y, \mathbb{R})$, and Fenchel–Moreau duality on compact Hausdorff spaces (Sections 2, 3, and 5).
- [`Coherent.lean`](Papers/arxiv_2209_08137/Coherent.lean): Dual representation of Fatou coherent monetary utility functions on $C_b(X)$ over a Polish space $X$, proved via the Stone–Čech compactification $\beta X$ and Baire category (Section 1, Theorem 1; Section 3, Lemma 1) as well as via the metrizable compactification $K$ and infimal convolution (Section 4).
- [`Concave.lean`](Papers/arxiv_2209_08137/Concave.lean): Fenchel–Moreau variational representation of Fatou concave monetary utility functions on $C_b(X)$ over a Polish space $X$ (Section 5, Theorem 3) and upper semicontinuity along uniformly bounded pointwise convergent sequences (Section 1, Remark 1).
- [`BorelExtension.lean`](Papers/arxiv_2209_08137/BorelExtension.lean): Variational extension of Fatou concave monetary utility functions from $C_b(X)$ to bounded Borel measurable functions and the $[0, 1]$ non-uniqueness counterexample comparing the pointwise infimum and meagre essential infimum (Section 6).
- [`UnboundedContinuous.lean`](Papers/arxiv_2209_08137/UnboundedContinuous.lean): Automatic Fatou property for concave monetary utility functions on $C(X, \mathbb{R})$ over first-countable (in particular, Polish) spaces and locally finite peak sequences for sequences without convergent subsequences (Section 7, Theorem 4 and Lemma 3).
- [`ContinuousRepresentation.lean`](Papers/arxiv_2209_08137/ContinuousRepresentation.lean): Compactly supported probability-measure representation of coherent monetary utility functions on $C(X, \mathbb{R})$ over a Polish space $X$ (Section 1, Theorem 2; Section 7, Theorem 5).
