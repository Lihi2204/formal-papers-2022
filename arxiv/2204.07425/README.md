# Finding Hall Blockers by Matrix Scaling (`arXiv:2204.07425v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Koyo Hayashi, Hiroshi Hirai, and Keiya Sakabe, *"Finding Hall Blockers by Matrix Scaling"* (`matrixscaling_rev.tex`, `arXiv:2204.07425v2`, updated 2023-06-15; published in *Mathematics of Operations Research*, DOI [`10.1287/moor.2022.0198`](https://doi.org/10.1287/moor.2022.0198)), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture axioms.

## Source & Attribution

- **Title**: *Finding Hall Blockers by Matrix Scaling*
- **Author(s)**: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe
- **Copyright**: Copyright © 2023 Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07425 (`arXiv:2204.07425v2`); DOI: https://doi.org/10.1287/moor.2022.0198; Mathematics of Operations Research
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All definitions, lemmas, propositions, theorems, and corollaries in `matrixscaling_rev.tex` (`arXiv:2204.07425v2`, plus the polygon/block-triangularization diagram in `diagram1.pdf`) are formalized faithfully inside `namespace Papers.arxiv_2204_07425`. Minor statement boundary discrepancies identified in `arXiv:2204.07425v2` (the `1 × 1` / `m ≥ 2` hypothesis in Corollary 2.6, the zero-column boundary in Lemma 2.7(2), and approximate vs. exact scaling in the Bregman–Sinkhorn–Knopp Theorem 2.11) are witnessed by genuine-carrier counterexamples in `BoundaryCounterexamples.lean` and detailed together with their sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2204_07425/`)

- [`Papers/arxiv_2204_07425.lean`](Papers/arxiv_2204_07425/) — Umbrella module re-exporting all twelve formalization modules below.
- [`Defs.lean`](Papers/arxiv_2204_07425/Defs.lean) — Section 1–2 preliminaries and forward-KL foundations: `IsSupportStable`, `neighborColFinset`, `neighborColWeight`, `isPolymatroidFn_neighborColWeight`, Pinsker's inequality Lemma 1.1 (Eq. `(1.1)`), Rothblum–Schneider Theorem 2.1, `ℓ₁` marginal error lower bound Lemma 2.2, forward-KL alternating minimization, 3/4/5-point properties, sublinear decay, and Sinkhorn limit convergence (`sinkhornLimit`, `bregman_sinkhorn_knopp_approx`, `bregman_sinkhorn_knopp_exact`).
- [`KLReversed.lean`](Papers/arxiv_2204_07425/KLReversed.lean) — Discrete KL Pythagorean inequality Lemma 1.2, reversed-KL (`D(N ‖ M)`) alternating minimization Lemma 2.7, Csiszár–Tusnády 3/4/5-point property Proposition 2.8, `(C/R) M_0` sublinear decay Lemma 2.9, Csiszár–Tusnády optimality Theorem 2.10 (`isMinOn_extRelEntropy_rev_sinkhornLimit`), and Lemma 2.12(1) (`extRelEntropy_rowMargScale_rev_eq_klDivWithTop`).
- [`GeometricScaling.lean`](Papers/arxiv_2204_07425/GeometricScaling.lean) — Section 2.1 geometric programming formulation: scaling-vector Sinkhorn iterates `sinkhornScaleVecs`, matrix capacity `capacity` (Eq. `(2.2)`), alternating minimization, Theorem 2.3, log-capacity decrement Lemma 2.4 (Eq. `(2.3)`), unconstrained geometric programs bridged to `Optimization.Posynomial` (`unconstrainedGP`) and unboundedness certificates Lemma 2.5, and Corollary 2.6.
- [`BoundaryCounterexamples.lean`](Papers/arxiv_2204_07425/BoundaryCounterexamples.lean) — `0`-`sorry` standard-axiom counterexamples on `Fin 1 × Fin 1` and `Fin 2 × Fin 2` witnessing the boundary discrepancies in `arXiv:2204.07425v2` recorded in [Formalization Notes](#formalization-notes).
- [`ApproxPolytope.lean`](Papers/arxiv_2204_07425/ApproxPolytope.lean) — Approximate row-marginal polytope `approxRowPolytope` (`P(A, c)`), four-way equivalence with `colMarginSlice A c` and `basePolyhedron (neighborColWeight A c)` (Eqs. `(2.9)`, `(3.1)`, and `(3.3)`), Lemma 2.12(2), existence/uniqueness of the minimizer in Eq. `(3.2)`, and `O(1 / ℓ)` marginal convergence Lemma 2.13.
- [`ExtremeStable.lean`](Papers/arxiv_2204_07425/ExtremeStable.lean) — Convex hull `convSupportStable A r c` (`Conv S`), extreme support-stable pairs, Lemma 3.1, ordered critical chain `(extremeRowSet, extremeColSet)`, Dulmage–Mendelsohn block partition `(extremeRowBlock, extremeColBlock)` (Eq. `(3.6)`), and Lemma 3.2.
- [`PolymatroidMinimizer.lean`](Papers/arxiv_2204_07425/PolymatroidMinimizer.lean) — Closed-form optimal row marginal `optRowMarginal` (`ρ*`, Eq. `(3.7)`), KKT optimality Proposition 3.3 (Eq. `(3.8)`), and Theorem 3.4 / block-diagonalization of `(M*, N*)`.
- [`RefinedLimit.lean`](Papers/arxiv_2204_07425/RefinedLimit.lean) — Parametric optimization Eq. `(3.9)`, critical-parameter distributive lattice `MaximizerPair`, maximal covering chains `RefinedChain`, refined partition Eq. `(3.10)`, exact diagonal block scalability Lemma 3.5 (`refinedBlock_exactScalable`), and refined Sinkhorn limit Theorem 3.6.
- [`BipartiteGraph.lean`](Papers/arxiv_2204_07425/BipartiteGraph.lean) — Section 4 bipartite biadjacency bridge on `SimpleGraph (U ⊕ V)`, balanced Hall theorem (`|U| = |V|`, `hall_perfectMatching_iff`), König–Egerváry theorem (`konig_egervary_maxMatching`) via `TauCeti.Combinatorics.Hall.Deficiency`, and monotone ordering prefix machinery.
- [`ExtremeHallBlocker.lean`](Papers/arxiv_2204_07425/ExtremeHallBlocker.lean) — General nonnegative matrix support bridge (`G(A) = G`), extreme subsets `IsExtremeSubset`, extreme Hall blockers `IsExtremeHallBlocker`, block marginal ratios `|J_k| / |I_k|`, and min/max-cardinality maximum-deficiency extreme Hall blockers.
- [`HallBlockerScaling.lean`](Papers/arxiv_2204_07425/HallBlockerScaling.lean) — Section 4.1 `Sinkhorn & Sorting Scaling Vectors` algorithm, `-4 / n^2` one-step log-capacity decrement, `(1/4) n^2 log(m A_max / A_min)` threshold, Theorem 4.1 for general nonnegative `A` with `G(A) = G` and `biadjMatrix G`, and concrete `Fin 3 ⊕ Fin 3` non-vacuity witness `nonvacuous_hallBlocker_scalingVecs`.
- [`HallBlocker.lean`](Papers/arxiv_2204_07425/HallBlocker.lean) — Section 4.2 `Sinkhorn & Sorting Marginals` algorithm, Lemma 4.4, initial entropy bound Lemma 4.5, Theorem 4.3 (`16 n^6 log(n A_max / A_min)` recovery of all extreme Hall blockers, maximum deficiency, and maximum matching size via König–Egerváry), `biadjMatrix G` specializations, and concrete `Fin 3 ⊕ Fin 3` non-vacuity witnesses (`nonvacuous_hallBlocker_graph`, `nonvacuous_hallBlocker_weightedMatrix`).

### Reusable Shared Foundations (`PaperLib/`)

- `PaperLib/InformationTheory/KullbackLeibler/ExtendedDiscrete.lean` — Extended discrete KL divergence `klDivWithTop`, `discreteKLDiv`, Klein/Gibbs inequalities, fiber-sum contraction, rescaled Pinsker inequality, lower semicontinuity, and strict convexity.
- `PaperLib/Analysis/Matrix/NonnegativeScaling.lean` — Matrix `extRelEntropy`, `supportCone`, `rowMarginSlice`, `colMarginSlice`, Pythagorean identities, `ApproxScalable`, and Rothblum–Schneider approximate/exact scalability theorems.
- `PaperLib/Analysis/Matrix/SinkhornStep.lean` — `I`-projection support maximality, `rowMargScale`, `colMargScale`, `sinkhornColIter`, `sinkhornPair`, and alternating-step variational characterizations.
- `PaperLib/Analysis/Matrix/AlternatingKL.lean` — Csiszár–Tusnády 3-, 4-, and 5-point properties, unconditional and normalized $O(1/\ell)$ sublinear decay, and Bregman–Sinkhorn–Knopp limit theorems.
- `PaperLib/Optimization/GeometricProgramming/Basic.lean` — Positive orthant exponential/logarithmic coordinate maps, monomials, posynomials, and convexity of `log ∘ eval ∘ coordExp`.
- `PaperLib/Optimization/Combinatorial/Submodular.lean` — Polymatroid rank functions `IsPolymatroidFn`, extended polymatroids, and base polyhedra `basePolyhedron`.
- `PaperLib/Analysis/Convex/KreinMilman.lean` — Compactness of finite convex hulls and the Krein–Milman theorem `convexHull_extremePoints`.

## Formalization Notes

This note documents mathematical boundary discrepancies between the compiled preprint
`matrixscaling_rev.tex` (`arXiv:2204.07425v2`, *"Finding Hall Blockers by Matrix Scaling"*, by Koyo Hayashi, Hiroshi Hirai, and Keiya Sakabe; published in *Mathematics of Operations Research*, DOI `10.1287/moor.2022.0198`) and the exact statements formalized in `Papers/arxiv_2204_07425/`. Every boundary discrepancy below is witnessed by a `0`-`sorry` counterexample under standard Lean axioms in [`Papers/arxiv_2204_07425/BoundaryCounterexamples.lean`](Papers/arxiv_2204_07425/BoundaryCounterexamples.lean), alongside its sharp repaired theorem.

### Mathematical Discrepancies (`arXiv:2204.07425v2`)

1. **Corollary 2.6 — `1 × 1` / $m \ge 2$ boundary (`matrixscaling_rev.tex:580-588`, `arXiv:2204.07425v2`)**
   - **Preprint statement**: Let $A_{\min} := \min \{A_{ij} \mid i, j : A_{ij} > 0\}$. Then $A$ is not approximately $(r, c)$-scalable iff there are scaling vectors $x, y$ with $\kappa(x, y) \le A_{\min}$, and for such $x, y$, $x_k y_\ell < \prod_i x_i^{r_i/R} \prod_j y_j^{c_j/C}$ whenever $A_{k\ell} > 0$.
   - **Discrepancy**: Lemma 2.5 (`matrixscaling_rev.tex:530`) assumes $m \ge 2$ positive terms in the unconstrained geometric program, whereas Corollary 2.6 omits $m = |\operatorname{supp}(A)| \ge 2$ while Section 2 allows $1 \times 1$ matrices. For $A = (1)$ with $r = c = x = y = (1)$, $A$ is exactly $(r, c)$-scalable and $\kappa(x, y) = 1 \le A_{\min}$, yet $x_1 y_1 = 1 \not< 1$.
   - **Formalized counterexample**: `Papers.arxiv_2204_07425.boundary_cor_certificate_oneByOne` on `Fin 1 × Fin 1` (`BoundaryCounterexamples.lean`).
   - **Sharp repair**: `not_approxScalable_iff_exists_capacity_le` and `scaling_vec_lt_geomMean_of_capacity_le` explicitly require `2 ≤ supportCard A`, while `not_approxScalable_iff_exists_capacity_lt` establishes an unconditional `1 × 1`-valid equivalence using strict inequality $\kappa(x, y) < A_{\min}$ (`GeometricScaling.lean`). In Section 4.1 (`Theorem 4.1`), nonexistence of a perfect matching automatically forces `2 ≤ supportCard A` (`two_le_supportCard_of_no_perfectMatching` in `HallBlockerScaling.lean`).

2. **Lemma 2.7(2) — Column-normalization minimum on zero-column matrices (`matrixscaling_rev.tex:649-655`, `arXiv:2204.07425v2`)**
   - **Preprint statement**: For every $M \in \mathcal{M}$ (`supportCone A`), $\inf_{N \in \mathcal{C}} D(N \| M) = D(C(M) \| M)$.
   - **Discrepancy**: When $M \in \operatorname{supportCone} A$ has a zero column sum $(M^\top \mathbf{1})_j = 0$ (which is permitted in $\mathcal{M}$ even under `A > 0` and `c > 0`), column $j$ of `colMargScale c M` is identically zero, so `colMargScale c M ∉ colMarginSlice A c` and `extRelEntropy (colMargScale c M) M = ↑(-Real.log 2) < ⊤ = klDivWithTop c (Mᵀ 1)`, whereas every $N \in \operatorname{colMarginSlice} A\,c$ has $D(N \| M) = \infty$. (Part (1), $\inf_{M \in \mathcal{R}} D(N \| M) = D(N \| R(N))$, holds unconditionally for all $N \in \mathcal{M}$, as formalized in `alternating_row_inf_rev`.)
   - **Formalized counterexample**: `Papers.arxiv_2204_07425.boundary_lem_alternating_col_rev_witness` on `Fin 2 × Fin 2` (`BoundaryCounterexamples.lean`).
   - **Sharp repair**: `alternating_col_inf_rev` establishes `IsLeast ((fun N ↦ extRelEntropy N M) '' colMarginSlice A c) (klDivWithTop c (fun j ↦ ∑ i, M i j))` unconditionally, and `alternating_col_min_rev_iff` proves `extRelEntropy (colMargScale c M) M` attains that minimum over `colMarginSlice A c` iff `∀ j, 0 < ∑ i, M i j` (`KLReversed.lean`).

3. **Theorem 2.11 — Bregman–Sinkhorn–Knopp approximate vs. exact scaling (`matrixscaling_rev.tex:714-717`, `arXiv:2204.07425v2`)**
   - **Preprint statement**: Under approximate $(r, c)$-scalability (`ApproxScalable A r c`), the Sinkhorn limit $M^* = N^*$ is stated to be an $(r, c)$-scaling of $A$ (defined in Section 2 at `matrixscaling_rev.tex:348-355` as $u_i A_{ij} v_j$ for positive vectors $u, v$).
   - **Discrepancy**: An approximately $(r, c)$-scalable matrix can have Sinkhorn limit `sinkhornLimit A r c` with zeros on $\operatorname{supp}(A)$, so no positive diagonal vectors $(u, v)$ realize it as `u i * A i j * v j`.
   - **Formalized counterexample**: `Papers.arxiv_2204_07425.boundary_thm_bregman_sinkhorn_exact_witness` on `Fin 2 × Fin 2` with upper-triangular $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $r = c = (1, 1)$ (`BoundaryCounterexamples.lean`).
   - **Sharp repair**: `bregman_sinkhorn_knopp_approx` proves convergence to the unique KL minimizer in `rowMarginSlice A r ∩ colMarginSlice A c` under `ApproxScalable`, while `bregman_sinkhorn_knopp_exact` proves exact positive diagonal factors exist when `ExactScalable` holds (`Defs.lean`).

### Minor Typographical Corrections Reflected in Formalization

- `matrixscaling_rev.tex:397` (Lemma 2.2): writes $2 \max_{X \sqcup Y \in \mathcal{S}} r(X) + c(Y) - (R + C)/2$ without parentheses around $r(X) + c(Y) - (R + C)/2$; the proof at line 411 establishes $2r(X) + 2c(Y) - R - C$ (`l1_marginals_ciSup_lower_bound` in `Defs.lean`).
- `matrixscaling_rev.tex:1092`: writes $J_{\kappa,\beta}$ for $J_{\kappa,\alpha}$ (`refinedColBlock` in `RefinedLimit.lean`).
- `matrixscaling_rev.tex:1268`: writes $X \sqcup ([n] \setminus \Gamma(X))$ for $X \sqcup (V \setminus \Gamma(X))$ (`IsExtremeSubset` in `ExtremeHallBlocker.lean`, where $|U| = |V| = n$).
