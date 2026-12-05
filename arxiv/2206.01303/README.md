# Spaces of Bounded Measurable Functions Invariant Under a Group Action (`arXiv:2206.01303v1`)

Lean 4 formalization of Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`).

## Formalization Notes

All compiled definitions, remarks, lemmas, theorems, corollaries, and proofs in Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`), are mathematically sound as stated and were formalized directly in `Papers/arxiv_2206_01303/` without mathematical modifications.

- **Remark 2.10 (Existence and uniqueness of $G$-collections):** In Remark 2.10, the paper notes that a $G$-collection does not always exist for an arbitrary compact group $G$ acting continuously and transitively on a compact Hausdorff space $X$, although a pre-$G$-collection lacking at most condition $(*)$ exists by the Peter–Weyl theorem and is unique. To illustrate this remark concretely alongside the abstract theory, `TorusHardy.lean` and `Classification.lean` formalize both the uniqueness of $G$-collection blocks (`unique_block_of_isGCollection`) and an explicit example on $G = X = U(2)$ acting by left multiplication (`not_isGCollection_of_mem_unitaryTwoColSpace_e0`), where a 2-dimensional column space violates condition $(*)$ because the stabilizer of the identity is trivial.

## Source & Attribution

- **Title**: *Spaces of Bounded Measurable Functions Invariant Under a Group Action*
- **Author(s)**: Samuel A. Hokamp
- **Copyright**: Copyright © 2022 Samuel A. Hokamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01303 (`arXiv:2206.01303v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Let $X$ be a compact Hausdorff space acted on continuously and transitively by a compact Hausdorff group $G$, and let $\mu$ be the unique regular $G$-invariant Borel probability measure on $X$. When $C(X, \mathbb{C})$ admits a $G$-collection $\mathscr{G} = (H_i)_{i \in I}$ of closed $G$-minimal subspaces satisfying pairwise $L^2(\mu)$-orthogonality, Hilbert direct-sum completeness $L^2(\mu) = \bigoplus_{i \in I}^2 H_i$, and the one-dimensional stabilizer intersection property $\dim_{\mathbb{C}}(H_i \cap H(x)) = 1$, every weak*-closed $G$-invariant subspace $Y \subseteq L^\infty(\mu)$ is uniquely determined by the algebraic direct sum $E_\Omega = \sum_{i \in \Omega} H_i$ via
$$Y = \overline{E}_\Omega^*, \qquad \Omega = \{i \in I : \pi_i Y \neq 0\},$$
where $\pi_i$ denotes the orthogonal projection of $L^2(\mu)$ onto $\overline{H_i}^2$.

## Module Map

- [`Papers/arxiv_2206_01303.lean`](Papers/arxiv_2206_01303/): Root umbrella module re-exporting all nine formalization leaves inside `namespace Papers.arxiv_2206_01303`.
- [`ActionInvariance.lean`](Papers/arxiv_2206_01303/ActionInvariance.lean): $G$-invariant subsets and subspaces, $G$-equivariant operators (Definition 2.6), $G$-minimal subspaces (Definition 2.7), stabilizer-invariant subspaces $H(x)$ (Definition 2.8), and bijective linear isometries $L_\alpha$ on $C(X, \mathbb{C})$ (Theorem 3.1 and Corollary 3.2 for $C(X)$).
- [`InvariantMeasure.lean`](Papers/arxiv_2206_01303/InvariantMeasure.lean): Weil's unique regular $G$-invariant Borel probability measure $\mu$ (Equation (2.1) and Remark 2.5), orbit-integral identities, bijective linear isometries $L_\alpha$ on $L^p(\mu)$ for $1 \le p \le \infty$ (Theorem 3.1, Corollary 3.2), Hölder duality switching (Remark 2.2), and strong orbit continuity in $L^p(\mu)$ for $1 \le p < \infty$.
- [`WeakStarLp.lean`](Papers/arxiv_2206_01303/WeakStarLp.lean): Weak* topology on `Lp 𝕜 ∞ μ` induced by integral pairings against `Lp 𝕜 1 μ` and isometric isomorphism with `WeakDual 𝕜 (Lp 𝕜 1 μ)`.
- [`WeakStarClosure.lean`](Papers/arxiv_2206_01303/WeakStarClosure.lean): Weak*-closed sets, weak* closures, Hahn–Banach $L^1(\mu)$-annihilator separation, and the convex closure comparison $\overline{Y}^* \subseteq \overline{Y}^p \cap L^\infty(\mu)$ for $1 \le p < \infty$ (Remark 2.1).
- [`HaarSmoothing.lean`](Papers/arxiv_2206_01303/HaarSmoothing.lean): Bochner Haar-convolution smoothing on $C(X, \mathbb{C})$, its bounded extension $L^2(\mu) \to C(X, \mathbb{C})$, density of $Y \cap C(X, \mathbb{C})$ in closed $G$-invariant subspaces of $L^p(\mu)$ ($1 \le p < \infty$), and compatibility of uniform and $L^2(\mu)$ closures.
- [`WeakStarInvariance.lean`](Papers/arxiv_2206_01303/WeakStarInvariance.lean): Weak*-homeomorphic group action $L_\alpha$ on $L^\infty(\mu)$ (Theorem 3.3), $G$-invariance of weak* closures (Corollary 3.4), weak* orbit continuity $\alpha \mapsto g \circ \varphi_\alpha$ (Lemma 5.1), separation of $g \notin \overline{Y}^*$ from $\overline{Y}^2$ (Lemma 4.3), and $\overline{Y}^* = \overline{Y}^2 \cap L^\infty(\mu)$ (Remark 4.4).
- [`TorusHardy.lean`](Papers/arxiv_2206_01303/TorusHardy.lean): Concrete $n$-torus trigonometric characters on `Fin n → Circle`, Hilbert orthogonal decomposition of $L^2(\mathbb{T}^n)$, the weak*-closed translation-invariant Hardy space $H^\infty(\mathbb{T}^n) \le L^\infty(\mathbb{T}^n)$, and the $U(2)$ example showing failure of condition $(*)$ (Remark 2.10).
- [`GCollection.lean`](Papers/arxiv_2206_01303/GCollection.lean): Pre-$G$-collections and $G$-collections (Definition 2.9), orthogonal projections $\pi_i$ and their $G$-equivariance (Definition 2.11, Remark 2.12), algebraic direct sums $E_\Omega$ (Definition 2.13, Remark 2.14), unconditional $L^2(\mu)$ expansion $f = \sum_{i \in I} \pi_i f$ (Remark 2.15), and closure characterizations of $\overline{E}_\Omega^2$ and $\overline{E}_\Omega^*$ (Remarks 2.16, 3.5, and 4.5).
- [`Classification.lean`](Papers/arxiv_2206_01303/Classification.lean): Stabilizer-group averaging, classification of closed $G$-invariant subspaces of $C(X, \mathbb{C})$ and $L^p(\mu)$ for $1 \le p < \infty$ (Theorem 4.2, corresponding to Theorem 5.1 of Hokamp, *Spaces of continuous and measurable functions invariant under a group action*, `arXiv:2110.12060`), the main classification theorem for weak*-closed $G$-invariant subspaces of $L^\infty(\mu)$ (Theorem 4.1), uniqueness of $G$-collection blocks (Remark 2.10), and concrete instantiation on $H^\infty(\mathbb{T}^n)$.

## Scope

Every compiled definition, remark, lemma, theorem, corollary, and proof in `arXiv:2206.01303v1`—including Theorem 4.1 (characterization of weak*-closed $G$-invariant subspaces of $L^\infty(\mu)$) and Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`)—is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 consists solely of open research questions (`Future Questions`) and contains no mathematical claims.
