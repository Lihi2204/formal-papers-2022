# Characterizations of Functions in Wandering Subspaces of the Bergman Shift via the Hardy Space of the Bidisc

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Shunhua Sun, Anjian Xu
- **Source**: `arXiv:2209.08981v2` (*Science China Mathematics*, DOI: `10.1007/s11425-022-2011-6`)
- **Umbrella module**: `Papers.arxiv_2209_08981` (`Papers/arxiv_2209_08981.lean`)
- **Axiomatic foundation**: Unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

- **Paper**: Shunhua Sun and Anjian Xu, *Characterizations of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc*, `arXiv:2209.08981v2` (*Science China Mathematics*, DOI: `10.1007/s11425-022-2011-6`).

---

### 1. Section 2, Theorem 2.8, Equation `(2)` (`main.tex`, lines 206–227): Weight $(j + 1)$ vs. $j$

#### Source Statement (`arXiv:2209.08981v2`, `main.tex:206–213`)

For $q \in \mathcal{H}$ with slice expansion $q(0, w) = \sum_{k=0}^\infty q_k w^k$, Equation `(2)` in Theorem 2.8 characterizes a closed subspace $\mathcal{W} \subseteq \mathcal{H}$ being the wandering subspace $\mathcal{M} \ominus B\mathcal{M}$ of an invariant subspace $\mathcal{M}$ of $B$ by the condition that every $q \in \mathcal{W}$ satisfies, for all $k > 0$,
\[
  \sum_{j=0}^\infty j\,q_j\overline{q_{j+k}} = 0
  \qquad \text{and} \qquad
  \sum_{j=0}^\infty j\,q_{j+k}\overline{q_j} = 0.
\]

#### Mathematical Explanation

In the proof of Theorem 2.8 (`main.tex:222–224`), the double sum
\[
  \sum_{j=0}^\infty \langle T_w^{*j} q(0, w),\, T_w^{*(j+k)} q(0, w) \rangle_{H^2(\mathbb{T})}
  = \sum_{j=0}^\infty \sum_{r=j}^\infty q_r \overline{q_{r+k}}
\]
counts each index $r \ge 0$ across $j = 0, 1, \dots, r$, producing $(r + 1)$ copies of $q_r \overline{q_{r+k}}$ — matching the radial-derivative Dirichlet inner product $\sum_{k=0}^\infty (k + 1) f_k \overline{g_k}$ derived immediately beforehand in Remark 2.7 (`main.tex:201`). Writing $j$ in place of $(j + 1)$ on line 224 and in Equation `(2)` drops the $j = 0$ multiplicity and shifts every weight down by $1$, which affects both implications of Theorem 2.8:

1. **Sufficiency**: Let $q = p_0 + p_1 = 1 + z + w \in \mathcal{H}$ (`Papers.arxiv_2209_08981.unweightedCoeffWitnessVec`) and $\mathcal{W} = \mathbb{C} q$ (`Papers.arxiv_2209_08981.unweightedCoeffWitnessSubspace`). Here $q(0, w) = 1 + w$, so $q_0 = 1$, $q_1 = 1$, and $q_n = 0$ for all $n \ge 2$. Every element of $\mathcal{W}$ satisfies $\sum_{j=0}^\infty j q_j \overline{q_{j+k}} = 0$ and $\sum_{j=0}^\infty j q_{j+k} \overline{q_j} = 0$ for all $k > 0$ (as the $j = 0$ term is multiplied by $0$ and $q_{1+k} = 0$ for $k \ge 1$), yet $\langle B q, q \rangle_{\mathcal{H}} = 1 \neq 0$, so $\mathcal{W}$ is not the wandering subspace of any $B$-invariant subspace $\mathcal{M}$.
   - Formalized in `Papers/arxiv_2209_08981/CoefficientCriterion.lean` as `Papers.arxiv_2209_08981.counterexample_sufficiency_unweighted_sliceZeroCoeff`.

2. **Necessity**: Let $\mathcal{M} = U\bigl(\{f \in L_a^2(\mathbb{D}) : f(1/2) = 0\}\bigr) \subseteq \mathcal{H}$ (`Papers.arxiv_2209_08981.halfZeroBergmanSubspace`), the closed $B$-invariant subspace corresponding to functions vanishing at $1/2 \in \mathbb{D}$. Its wandering subspace $\mathcal{M} \ominus B\mathcal{M}$ contains the nonzero element $q = U\bigl(1 - \frac{9}{16}(1 - z/2)^{-2}\bigr)$ (`Papers.arxiv_2209_08981.halfZeroWanderingVec`), whose slice coefficients are $q_0 = 7/16$ and $q_n = -\frac{9}{16}(1/2)^n$ for $n \ge 1$. At $k = 1$, the unweighted series evaluates to
   \[
     \sum_{j=0}^\infty j\,q_j\overline{q_{j+1}} = \frac{9}{128} \neq 0,
   \]
   whereas the $(j + 1)$-weighted series vanishes identically for all $k > 0$.
   - Formalized in `Papers/arxiv_2209_08981/CoefficientCriterion.lean` as `Papers.arxiv_2209_08981.counterexample_necessity_unweighted_sliceZeroCoeff`.

#### Amended Statement

Replacing the factor $j$ by $(j + 1)$ yields the sharp necessary and sufficient coefficient criterion: a closed subspace $\mathcal{W} \subseteq \mathcal{H}$ is the wandering subspace $\mathcal{M} \ominus B\mathcal{M}$ of a closed $B$-invariant subspace $\mathcal{M}$ if and only if every $q \in \mathcal{W}$ satisfies
\[
  \sum_{j=0}^\infty (j + 1)\,q_j\overline{q_{j+k}} = 0
  \qquad \text{and} \qquad
  \sum_{j=0}^\infty (j + 1)\,q_{j+k}\overline{q_j} = 0
  \qquad \text{for all } k > 0.
\]
Formalized in `Papers/arxiv_2209_08981/CoefficientCriterion.lean` as `Papers.arxiv_2209_08981.exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff`.

## Source & Attribution

- **Title**: *Characterizations of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc*
- **Author(s)**: Shunhua Sun, Anjian Xu
- **Copyright**: Copyright © 2022 Shunhua Sun, Anjian Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08981 (`arXiv:2209.08981v2`); DOI: https://doi.org/10.1007/s11425-022-2011-6 (*Science China Mathematics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, and mathematical remarks of `arXiv:2209.08981v2` under standard Lean axioms:

1. **Bidisk Hardy Lift of the Bergman Shift (Section 1, Proposition 2.1, Remarks 2.7 & 2.10)**:
   - Realizes the boundary Hardy Hilbert space $H^2(\mathbb{T}^2)$ (`UnitAddTorus.PolydiskHardySpace (Fin 2)`), its doubly commuting pure coordinate shifts $T_z, T_w$ (`UnitAddTorus.coordShift`), the homogeneous symmetric polynomials $p_n(z, w) = \sum_{i=0}^n z^i w^{n-i}$ (`Papers.arxiv_2209_08981.rudinPoly`), Rudin's symmetric subspace $\mathcal{H}$ (`Papers.arxiv_2209_08981.rudinSubspace` / `Papers.arxiv_2209_08981.SymmetricBidiskSpace`), and the diagonal-difference subspace $[z - w]$ (`Papers.arxiv_2209_08981.diagDiffSubmodule`), proving the orthogonal decomposition $H^2(\mathbb{T}^2) = \mathcal{H} \oplus [z - w]$ (`Papers.arxiv_2209_08981.isCompl_rudinSubspace_diagDiffSubmodule`).
   - Proves $P_{\mathcal{H}} T_z|_{\mathcal{H}} = P_{\mathcal{H}} T_w|_{\mathcal{H}}$ (`Papers.arxiv_2209_08981.rudinCompression_coordShift_zero_eq_one`), defines the compressed shift $B$ (`Papers.arxiv_2209_08981.bergmanCompression`), and constructs the unitary equivalence $U : L_a^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{H}$ (`Papers.arxiv_2209_08981.bergmanToRudinEquiv`) from the unweighted Bergman Hilbert space `Complex.DiskBergmanSpace 2` satisfying $U(z^n) = p_n(z, w) / (n + 1)$ and $U \circ M_z = B \circ U$.
   - Establishes the backward-shift series expansion $q(z, w) = \sum_{j=0}^\infty z^j T_w^{*j} q(0, w)$ in $H^2(\mathbb{T}^2)$ and on $\mathbb{D}^2$ (Proposition 2.1), together with the radial-derivative Dirichlet-space inner-product identity and backward-shift intertwining of Remarks 2.7 and 2.10 (`Papers.arxiv_2209_08981.dirichletToRudin`, `Papers.arxiv_2209_08981.inner_dirichletToRudin`, `Papers.arxiv_2209_08981.inner_dirichletToRudin_adjoint_bergmanCompression`).

2. **Functional, $H^1(\mathbb{D})$, Intermediate-Subspace, and Coefficient Characterizations (Section 2)**:
   - Proves almost-everywhere absolute summability and $L^1(\mathbb{T})$ norm convergence of the boundary cross-series $\sum_{j=0}^\infty T_w^{*j} q_1(0, w)\overline{T_w^{*j} q_2(0, w)}$ (`Papers.arxiv_2209_08981.boundaryOrbitCrossLp`).
   - Proves Theorem 2.2 (`Papers.arxiv_2209_08981.hasConstBoundaryOrbitSq_of_mem_wanderingSubspace`), Theorem 2.3 (`Papers.arxiv_2209_08981.exists_minimal_invariant_wanderingSubspace_eq`), Corollary 2.4 (`Papers.arxiv_2209_08981.exists_invariant_wanderingSubspace_eq_iff`), Remark 2.5 (`Papers.arxiv_2209_08981.forall_mem_span_pair_hasConstBoundaryOrbitSq_iff`), and Corollary 2.11 (`Papers.arxiv_2209_08981.exists_invariant_wanderingSubspace_eq_iff_mem_range_boundaryLp_one`, via the boundary embedding `Complex.DiskHardySpace.boundaryLp 1` of $H^1(\mathbb{D})$).
   - Proves Theorem 2.6 (`Papers.arxiv_2209_08981.exists_strict_intermediate_invariant_bergmanCompression`), establishing the existence of a strictly intermediate invariant subspace $\mathcal{N} \subsetneq \mathcal{L} \subsetneq \mathcal{M}$ whenever $\dim(\mathcal{N} \ominus B\mathcal{N}) < \infty$ and $\dim(\mathcal{M} \ominus B\mathcal{M}) = \infty$, accompanied by a concrete non-degenerate inhabitation witness (`Papers.arxiv_2209_08981.exists_witness_strict_intermediate_bergmanCompression`).
   - Proves the sharp repaired weighted coefficient criterion for Theorem 2.8 (`Papers.arxiv_2209_08981.exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff`) together with counterexamples to both directions of the unweighted formula (`## Formalization Notes`).

3. **Infinite-Dimensional Wandering Subspaces and Transfer Decomposition (Section 3)**:
   - Proves Proposition 3.1 (`Papers.arxiv_2209_08981.ae_tsum_sliceOrbit_mul_star_hilbertBasis` and `Papers.arxiv_2209_08981.ae_forall_tsum_sliceOrbit_mul_star_hilbertBasis`), formalizes the $\ell^2(\mathbb{N}, H^2(\mathbb{T}))$ and pointwise $\ell^2(\mathbb{N}, \mathbb{C})$ orbit embeddings and basis transfer operators of Definitions 3.2–3.3 (`Papers.arxiv_2209_08981.orbitLift`, `Papers.arxiv_2209_08981.pointwiseOrbitVec`, `Papers.arxiv_2209_08981.wanderingBasisTransfer`, `Papers.arxiv_2209_08981.pointwiseWanderingOp`), and establishes Proposition 3.4 (`Papers.arxiv_2209_08981.isometry_wanderingBasisTransfer`, `Papers.arxiv_2209_08981.ae_pointwiseWanderingOp_spec`), Proposition 3.5 (`Papers.arxiv_2209_08981.exists_unitary_intertwining_orbitLift`, `Papers.arxiv_2209_08981.exists_unitary_intertwining_pointwiseFiber_ae`), and Theorem 3.6 (`Papers.arxiv_2209_08981.wanderingBasisTransfer_comp`, `Papers.arxiv_2209_08981.ae_pointwiseWanderingOp_comp`), accompanied by an explicit strictly nested triple of infinite-index $B$-invariant subspaces (`Papers.arxiv_2209_08981.exists_witness_infinite_wandering_triple`).

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2209_08981/BidiskModel.lean` | Section 1 bidisk Hardy lift, $H^2(\mathbb{T}^2) = \mathcal{H} \oplus [z - w]$, compression $B$, unitary equivalence $U : L_a^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{H}$, Proposition 2.1, and Remarks 2.7 & 2.10 |
| `Papers/arxiv_2209_08981/WanderingCharacterization.lean` | Boundary backward-shift orbit series, Theorem 2.2, Theorem 2.3, Corollary 2.4, Remark 2.5, and Corollary 2.11 |
| `Papers/arxiv_2209_08981/CoefficientCriterion.lean` | Theorem 2.6 (+ non-degenerate witness), amended Theorem 2.8, and both genuine-carrier counterexamples |
| `Papers/arxiv_2209_08981/InfiniteWandering.lean` | Proposition 3.1, Definitions 3.2–3.3, Propositions 3.4–3.5, Theorem 3.6, and strictly nested infinite-index triple witness |
| `## Formalization Notes` | Documentation of the $(j + 1)$ vs. $j$ weight discrepancy in Theorem 2.8, Equation `(2)` |
