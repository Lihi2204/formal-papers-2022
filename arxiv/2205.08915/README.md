# Formalization of `arXiv:2205.08915v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Henrik Wilming, *"Correlations in typicality and an affirmative solution to the exact catalytic entropy conjecture"*, `arXiv:2205.08915v2` (published in *Quantum* 6, 858 (2022), DOI `10.22331/q-2022-11-10-858`).

## Formalization Notes

All references below are to the compiled source `exact_solution_cec.tex` (`arXiv:2205.08915v2`, published in *Quantum* 6, 858 (2022)).

### 1. Full Dimension and Open-Ball Property of $S_n(\rho)$ at the Maximally Mixed State

- **Location**: Unlabelled Lemma 4 in Section *The proof* (`exact_solution_cec.tex`, lines 241–248).
- **Source statement**: *"For every $\rho$ on $\mathbb{C}^d$, $S_n(\rho)$ is a compact convex set within the set of density matrices on $\mathbb{C}^d$ and $\mathbbm{1}/d \in S_n(\rho)$. Furthermore, $S_n(\rho)$ has full dimension within the set of density matrices."* (The proof adds: *"It has full dimension since in particular it includes an open ball around $\mathbbm{1}/d$."*)
- **Note**: When $\rho = \mathbbm{1}/d$ with $d \ge 2$ and $n \ge 1$, the tensor power $(\mathbbm{1}/d)^{\otimes n} = \mathbbm{1}/d^n$ commutes with every unitary on $(\mathbb{C}^d)^{\otimes n}$. Every state majorized by $(\mathbbm{1}/d)^{\otimes n}$ is therefore equal to $(\mathbbm{1}/d)^{\otimes n}$, so $S_n(\mathbbm{1}/d) = \{\mathbbm{1}/d\}$ is a zero-dimensional singleton: it does not contain a relative open ball in the set of density matrices and does not have full affine dimension $d^2 - 1$.
- **Compiling counterexample**:
  - `Papers.arxiv_2205_08915.marginalAverageSet_maximallyMixed_eq_singleton` (`MarginalAverageSet.lean`) proves $S_n(\mathbbm{1}/d) = \{\mathbbm{1}/d\}$ for every nonempty finite type `d` and `n > 0`.
  - `Papers.arxiv_2205_08915.counterexample_lemma4_maximallyMixed_fin2` (`MarginalAverageSet.lean`) exhibits the explicit qubit witness `ρ₀ = (2 : ℂ)⁻¹ • 1` on `Fin 2`, proving `ρ₀.IsDensityMatrix`, `marginalAverageSet n ρ₀ = {ρ₀}`, the absence of any positive-radius trace-distance ball of density matrices inside `marginalAverageSet n ρ₀`, and `affineSpan ℝ (marginalAverageSet n ρ₀) ≠ affineSpan ℝ {σ | σ.IsDensityMatrix}`.
- **Formalized statement**: Adding the hypothesis $\rho \neq \mathbbm{1}/d$ restores both conclusions: `exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed` and `affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed` (`MarginalAverageSet.lean`). In the proof of Lemma 1 (lines 308–309), the strict entropy gap $H(\rho) < H(\rho') \le \log_2 d$ excludes $\rho = \mathbbm{1}/d$.

### 2. Entropy-Gap Parameter $\delta$ in the Proof of Lemma 1

- **Location**: Proof of Lemma 1, Section *The proof* (`exact_solution_cec.tex`, lines 308–309).
- **Source argument**: After setting $H(\rho') - H(\rho) = 2\delta > 0$, the proof defines $C$ to be the convex set of density matrices $\tau$ with $H(\tau) \ge H(\rho) + \delta$ and sets $C_\varepsilon = S_{n_\varepsilon}(\rho)$ with $n_\varepsilon$ from Lemma 5 (lines 252–277) using the same parameter $\delta$, then invokes Corollary 7 (lines 293–303).
- **Formalization note**: Lemma 5 requires the strict gap $H(\tau) > H(\rho) + 2\delta$, which is not satisfied on $C = \{\tau \mid H(\tau) \ge H(\rho) + \delta\}$ with the same symbol $\delta$ (indeed, it fails even at $y = \rho'$, where $H(\rho') = H(\rho) + 2\delta$). Likewise, Corollary 7 requests $d(x, C_\varepsilon) < \varepsilon$ while Lemma 5 states $d(\tau, S_{n_\varepsilon}(\rho)) \le \varepsilon$.
- **Compiling counterexample**:
  - `Papers.arxiv_2205_08915.counterexample_proof_lemma1_delta_gap` (`CatalyticEntropy.lean`) exhibits `ρ = diagonal ![1, 0]` and `ρ' = (2 : ℂ)⁻¹ • 1` on `Fin 2` with `δ = (H(ρ') - H(ρ)) / 2 = 1 / 2 > 0`, showing `H(ρ) + δ ≤ H(ρ')` (`ρ' ∈ C`) while `¬ (H(ρ) + 2 * δ < H(ρ'))`.
- **Amended argument**: Passing $\delta' = \delta / 3 > 0$ and $\varepsilon' = \varepsilon / 2 > 0$ into Lemma 5 gives $H(\tau) \ge H(\rho) + \delta > H(\rho) + 2\delta'$ uniformly across $C$ and strict distance bound $< \varepsilon$ (`exists_mem_marginalAverageSet_of_posDef_of_entropy_lt` in `MultiCopyMajorization.lean`).

## Source & Attribution

- **Title**: *Correlations in typicality and an affirmative solution to the exact catalytic entropy conjecture*
- **Author(s)**: Henrik Wilming
- **Copyright**: Copyright © 2022 Henrik Wilming (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08915 (`arXiv:2205.08915v2`); DOI: https://doi.org/10.22331/q-2022-11-10-858; Quantum 6, 858 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems from the compiled manuscript `exact_solution_cec.tex` (`arXiv:2205.08915v2`, including Appendix A and the structural schematic in `transition_lemma.png`) are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external pillars or conjectured assumptions. In particular:

- Rather than invoking external smooth-entropy bounds from Holenstein–Renner (`[Holenstein2011]`), the uniform quantum typicality lemma (Lemma 5) is proved unconditionally from elementary i.i.d. Chebyshev concentration of surprisal and weak submajorization (`ChebyshevTypicality.lean` and `MarginalAverageSet.lean`).
- Both proof routes to the quantum exact catalytic entropy conjecture (Conjecture 1 [CEC]) discussed in the paper are formalized: the direct quantum route via multi-copy marginal majorization (Lemma 1) and the explicit quantum shift-catalyst construction of Appendix A (`exists_catalyst_unitary_of_entropy_lt_and_rank_le`), as well as the reduction from the classical exact catalytic entropy theorem (Theorem 2) via spectral diagonalization (`exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical`).
- The informal *Resource theories* and *Open problems* sections of the manuscript contain qualitative discussion and open questions rather than theorems, aside from the exact mutual information identity $I(S:C) = H(\rho') - H(\rho)$, which is formalized in both the quantum and classical settings (`quantumMutualInfoTwo_catalyst_unitary`, `quantumMutualInfoTwo_pos_of_catalyst_unitary`, `classicalMutualInfo_catalyst_perm`, and `classicalMutualInfo_pos_of_catalyst_perm`).
- A statement discrepancy in unlabelled Lemma 4 and a proof-step parameter mismatch in the proof of Lemma 1 in `arXiv:2205.08915v2` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`ConvexGeometry.lean`](Papers/arxiv_2205_08915/ConvexGeometry.lean) | Convex ball-distance separation (Lemma 6), interior-point approximation corollary (Corollary 7), and affine-subspace ball variant |
| [`ClassicalMajorization.lean`](Papers/arxiv_2205_08915/ClassicalMajorization.lean) | Base-2 Shannon entropy (`InformationTheory.shannonEntropyBase2`), support rank, Hartley entropy, permutation equivalence, classical majorization (`TauCeti.MajorizedBy` bridge), and strict Schur-concavity |
| [`ClassicalSubadditivity.lean`](Papers/arxiv_2205_08915/ClassicalSubadditivity.lean) | Bipartite/multipartite classical marginals, Gibbs' inequality and equality characterization, Shannon and Hartley subadditivity, and classical mutual information |
| [`ClassicalCatalysis.lean`](Papers/arxiv_2205_08915/ClassicalCatalysis.lean) | Catalyst and tensor-power permutation cancellation, classical shift-catalyst construction, and classical necessary conditions |
| [`ChebyshevTypicality.lean`](Papers/arxiv_2205_08915/ChebyshevTypicality.lean) | Universal surprisal variance bound, i.i.d. Chebyshev tail inequalities, and uniform majorized approximation in total variation |
| [`QuantumMajorization.lean`](Papers/arxiv_2205_08915/QuantumMajorization.lean) | Unitary equivalence, random-unitary quantum majorization, marginal average sets $S_n(\rho)$ (Definition 3), subsystem-permutation symmetrization, and trace-distance (`Matrix.traceDist`) contraction |
| [`UhlmannMajorization.lean`](Papers/arxiv_2205_08915/UhlmannMajorization.lean) | Schur's diagonal majorization theorem and Uhlmann's eigenvalue characterization of quantum majorization |
| [`QuantumSubadditivity.lean`](Papers/arxiv_2205_08915/QuantumSubadditivity.lean) | Quantum strict Schur-concavity (`Matrix.vonNeumannEntropyTwo`), multipartite/bipartite quantum entropy and rank subadditivity, unitary cancellation, and quantum mutual information (`Matrix.quantumMutualInfoTwo`) |
| [`MarginalAverageSet.lean`](Papers/arxiv_2205_08915/MarginalAverageSet.lean) | Compactness, convexity, maximally mixed collapse counterexample and repaired affine span of $S_n(\rho)$ (Lemma 4), and uniform quantum typicality (Lemma 5) |
| [`MultiCopyMajorization.lean`](Papers/arxiv_2205_08915/MultiCopyMajorization.lean) | Traceless Hermitian offset space, entropy-superlevel interiority, support compression, and quantum/classical multi-copy marginal majorization (Lemma 1) |
| [`QuantumCatalyticShift.lean`](Papers/arxiv_2205_08915/QuantumCatalyticShift.lean) | Direct quantum shift-catalyst unitary construction (Appendix A) and classical-to-quantum spectral catalytic lift |
| [`CatalyticEntropy.lean`](Papers/arxiv_2205_08915/CatalyticEntropy.lean) | Classical exact catalytic entropy theorem (Theorem 2), affirmative solution to quantum CEC (Conjecture 1 [CEC]), and non-vacuity/sharpness/formalization notes witnesses |

## Result Mapping

| Source item (`exact_solution_cec.tex`) | Primary Lean declaration(s) |
|:--- |:--- |
| Conjecture 1 (CEC), lines 168–178; Fig. 1 (top); Appendix A | `exact_catalytic_entropy_conjecture`, `exists_catalyst_unitary_of_entropy_lt_and_rank_le`, `exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical` |
| Lemma 1, lines 179–186; Fig. 1 (bottom) | `multiCopy_catalytic_majorization_iff`, `multiCopy_catalytic_majorization_iff'`, `exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le` |
| Majorization characterization, line 187 | `quantumMajorizes_iff_eigenvalues_mem_convexHull`, `quantumMajorizes_iff_classicalMajorizes_eigenvalues` |
| Theorem 2, lines 203–210 | `classical_catalytic_entropy_iff`, `classical_catalytic_entropy_permMatrix_iff`, `exists_catalyst_perm_of_entropy_lt_and_vecRank_le` |
| Mutual information identity, line 220 | `quantumMutualInfoTwo_catalyst_unitary`, `quantumMutualInfoTwo_pos_of_catalyst_unitary`, `classicalMutualInfo_catalyst_perm`, `classicalMutualInfo_pos_of_catalyst_perm` |
| Definition 3 ($S_n(\rho)$), lines 231–240 | `marginalAverageSet`, `avgMarginal`, `mem_marginalAverageSet_iff_exists_uniform_marginals` |
| Unlabelled Lemma 4 (on $S_n(\rho)$), lines 241–248 | `isCompact_marginalAverageSet`, `convex_marginalAverageSet`, `maximallyMixed_mem_marginalAverageSet`, `counterexample_lemma4_maximallyMixed_fin2`, `exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed`, `affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed` |
| Lemma 5 (Typicality), lines 252–277 | `exists_n_typicality_marginalAverageSet`, `exists_n_typicality_marginalAverageSet_lt` |
| Lemma 6 (Convex Geometry), lines 280–292 | `mem_of_ball_infDist_le_euclidean`, `mem_of_ball_infDist_le_normed` |
| Corollary 7 (Convex Geometry), lines 293–303 | `exists_eps_mem_of_interior_normed_lt`, `mem_of_affine_ball_infDist_le` |
| Non-vacuity and sharpness witnesses | `witness_joint_exact_catalytic_entropy_fin2`, `witness_sharpness_rank_drop_fin3`, `witness_sharpness_unitarily_equiv_fin2` |
