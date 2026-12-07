# Compactness of Integral Operators and Uniform Integrability on Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wolfhard Hansen, *Compactness of integral operators and uniform integrability on measure spaces* (`arXiv:2201.09080v1`).

## Formalization Notes

Formalized source: Wolfhard Hansen, *Compactness of integral operators and uniform integrability on measure spaces*, `arXiv:2201.09080v1` (`https://arxiv.org/abs/2201.09080`).

- **Measurability of `K_q f` on general measure spaces (Section 1)**: In Section 1 of the paper, boundedness of `Gq` is used to form the bounded linear operator `K_q : f ↦ G(fq)` on `E_b` with `‖K_q‖ = ‖Gq‖_∞`. On a general measure space `(E, E, μ)` that is not σ-finite (or s-finite), boundedness of `Gq` does not by itself guarantee measurability of `x ↦ ∫ G(x, y) f(y) q(y) dμ(y)` for every bounded measurable `f` (for instance, when `μ` is counting measure restricted to a non-measurable set, `G` is the diagonal indicator, and `q = 1`). The formalization makes this domain requirement explicit via the predicate `MapsToBoundedBorel G μ q`, which packages boundedness of `Gq` together with measurability of `K_q f` for all bounded measurable `f`, and defines `compactOperatorClass G μ` (`ℱ_co(G)`) using this condition. Under `[SFinite μ]` (in particular, on any σ-finite measure space), `mapsToBoundedBorel_of_sFinite` derives `MapsToBoundedBorel G μ q` automatically from boundedness of `Gq` via Tonelli's theorem, and `mem_compactOperatorClass_iff_of_sFinite` characterizes `ℱ_co(G)` directly by boundedness of `Gq` and compactness of `K_q`. Moreover, `mapsToBoundedBorel_of_mem_uniformIntegrableClass` establishes `MapsToBoundedBorel G μ q` for every weight `q ∈ ℱ_ui(G)` without any σ-finiteness assumption, so Lemma 1.1, Theorems 2.1–2.2, Corollaries 2.3–2.4, and Remark 2.5 hold on arbitrary measure spaces.

## Source & Attribution

- **Title**: *Compactness of integral operators and uniform integrability on measure spaces*
- **Author(s)**: Wolfhard Hansen
- **Copyright**: Copyright © 2022 Wolfhard Hansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09080 (`arXiv:2201.09080v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2201_09080.lean`](Papers/arxiv_2201_09080/): top-level module re-exporting all sections of the formalization.
- [`Papers/arxiv_2201_09080/Defs.lean`](Papers/arxiv_2201_09080/Defs.lean): Section 1 — nonnegative kernel integrals `Gf`, boundedness `IsBoundedKernelIntegral` and supremum norm `‖Gq‖_∞`, the weighted integral operator `K_q : BoundedBorelMap E ℝ →L[ℝ] BoundedBorelMap E ℝ` with exact operator norm `‖K_q‖ = ‖Gq‖_∞`, integrable-majorant uniform integrability `IsUniformlyIntegrableSet`, weight classes `compactOperatorClass` (`ℱ_co(G)`) and `uniformIntegrableClass` (`ℱ_ui(G)`), and Lemma 1.1 (convex-cone structure, vanishing of `G(1_{q = ∞} q)`, hereditary closure under `q' ≤ q`, and uniform `G`-tail decomposition closure).
- [`Papers/arxiv_2201_09080/MainTheorems.lean`](Papers/arxiv_2201_09080/MainTheorems.lean): Section 2 — Theorem 2.1 (`ℱ_ui(G) ⊆ ℱ_co(G)` when `ℱ_co(G)` contains a strictly positive weight), Theorem 2.2 (`ℱ_co(G) ⊆ ℱ_ui(G)` when `ℱ_ui(G)` contains a strictly positive weight), Corollary 2.3 (`ℱ_co(G) = ℱ_ui(G)` when both classes contain strictly positive weights), kernel monotonicity and Corollary 2.4 (`ℱ_co(G) ⊆ ℱ_co(G')` for `G' ≤ G`), Remark 2.5 (signed `EReal`-valued decomposition `q = q⁺ - q⁻`), and explicit infinite-dimensional examples on `(ℕ, Measure.count)`.
- [`Papers/arxiv_2201_09080/EuclideanExample.lean`](Papers/arxiv_2201_09080/EuclideanExample.lean): Section 3.1 — Proposition 3.1 (`ℱ ⊆ ℱ_ui(G)` and `ℱ_co(G) ⊆ ℱ_ui(G)` for radially dominated kernels on Borel subsets `E ⊆ ℝ^d`, `d ≥ 1`, witnessed by the Gaussian weight `x ↦ exp(-‖x‖²)`), together with specialization to fractional-Laplacian / Riesz potential kernels `‖x - y‖^{α - d}` (`0 < α < d`).
- [`Papers/arxiv_2201_09080/BalayageExample.lean`](Papers/arxiv_2201_09080/BalayageExample.lean): Section 3.2 — Fatou lower semicontinuity of `Gf` and Proposition 3.2 (`ℱ_ui(G) ⊆ ℱ_co(G)` for potential kernels `G` on a locally compact Hausdorff second-countable balayage space `(X, W)` with `0 < w₀ ≤ 1` whenever `Gq ∈ C(X)` for some Borel measurable `q > 0`).
- `## Formalization Notes`: formalization notes for `arXiv:2201.09080v1`.
