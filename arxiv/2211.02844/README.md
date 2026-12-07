# Formalization of arXiv:2211.02844v1 — *A reverse duality for the ASEP with open boundaries*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: G. M. Schütz, *A reverse duality for the ASEP with open boundaries*
  ([arXiv:2211.02844v1](https://arxiv.org/abs/2211.02844))
- **Source**: `main.tex`
- **Root module**: `Papers/arxiv_2211_02844.lean` (`Papers.arxiv_2211_02844`)
- **Companion PaperLib module**: `PaperLib/Probability/MarkovProcess/ReverseDuality.lean`
- **Scope**: Formalizes all sound definitions, lemmas, propositions, theorems, and corollaries of
  `arXiv:2211.02844v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  and provides compiling counterexamples and sharp repairs for all 12 source divergences
  under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *A reverse duality for the ASEP with open boundaries*
- **Author(s)**: Gunter M. Schütz
- **Copyright**: Copyright © 2022 Gunter M. Schütz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02844 (`arXiv:2211.02844v1`); DOI: https://doi.org/10.1088/1751-8121/acda6a; J. Phys. A: Math. Theor. 56 274001 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Canonical Architecture

1. **General `[Countable]` and Finite-State Reverse Duality (`PaperLib.Probability.MarkovProcess.ReverseDuality`, `MeasureDuality.lean`, `HamiltonianDuality.lean`)**:
   - Uses general finite-state reverse operator duality (`ProbabilityTheory.IsReverseDualOperator`,
     `Matrix.reversedGenerator`, `Matrix.generatorHamiltonian`), finite-dimensional invariant
     subspaces (`Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine`), and Perron–Frobenius
     irreducibility ergodicity for finite-state CTMCs under standard Lean axioms from reusable
     `PaperLib` infrastructure (`PaperLib/Probability/MarkovProcess/ReverseDuality.lean`).
   - Formalizes Section 2.2 (Definition 2.3, Theorem 2.4, Theorem 2.5, and
     Remarks 2.6–2.7 on time-reversal and self-duality) in full `[Countable]` state-space generality without
     `[Fintype]` narrowing (`MeasureDuality.lean`, `HamiltonianDuality.lean`), plus infinite `ℕ`
     positive and separating witnesses (`Papers.arxiv_2211_02844.natWalkGen`).
2. **Concrete Spin-Lattice & Exclusion Carriers (`LatticeOperators.lean`, `Operators.lean`, `ShockMeasures.lean`, `ShockProcess.lean`)**:
   - Models the open ASEP directly on `SpinConfig L := Fin L → Bool` over
     `Fin L ≃o Set.Icc Lm Lp`, with binary Kronecker indexing (`configToFin`), Pauli/XXZ similarity
     (`XXZChain.lean`), and `ShockConfig L N` ordered shock configurations (`|ShockConfig L N| =
     Nat.choose L N`).
   - Bridges `asepMatrix`, `rwMatrix`, and `shockMatrix` directly to
     `PaperLib.Probability.InteractingParticleSystem.JumpGenerator`,
     `ProbabilityTheory.swapCoord`, and
     `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`.
3. **Uniform Telescoping Closure & Sharp `iff` Equivalences (`ShockProjection.lean`, `ShockClosure.lean`, `ReverseDuality.lean`, `NShockDuality.lean`, `ShockEvolution.lean`)**:
   - Proves the `N`-shock closure identity
     `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMeasureVec`
     uniformly for all `1 ≤ N ≤ L`, `2 ≤ L`, avoiding handwaved bunch-partition combinatorics.
   - Establishes the sharp single-shock reverse-duality equivalence
     (`Papers.arxiv_2211_02844.reverseDual_oneShock_iff`), the sharp $1 \le N < L$ repaired
     equivalence (`Papers.arxiv_2211_02844.reverseDual_nShock_iff`) alongside the exact $N = L$
     criterion (`Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff`), single-shock spectral
     expansion (`Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`) and nonvanishing modes
     `Papers.arxiv_2211_02844.shockMode_ne_zero`, linear independence
     `Papers.arxiv_2211_02844.linearIndependent_shockMeasureVec_one`, and long-time CTMC convergence
     to `shockInvDist1` and `shockInvDistN`.
4. **Collegial Source Divergences, Counterexamples, and Repairs (`## Formalization Notes`)**:
   - Documents all 12 source divergences (signs, indices, missing hypotheses, $d_1 = 1$ /
     $N = L$ domain boundaries, and Equation (3.13) exponents) in `## Formalization Notes`
     below, each with a compiling Lean counterexample and sharp repaired theorem(s), plus 5 joint
     intended-domain witnesses in `ShockEvolution.lean`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2.1 (Definition 2.1, Definition 2.2, Equations (2.18)–(2.19), ll. 405–461, 705–718) | `LatticeOperators.lean` | `Papers.arxiv_2211_02844.SpinConfig`, `Papers.arxiv_2211_02844.latticeLen`, `Papers.arxiv_2211_02844.latticeOrderIso`, `Papers.arxiv_2211_02844.configToFin`, `Papers.arxiv_2211_02844.etaFlip`, `Papers.arxiv_2211_02844.etaSwap`, `Papers.arxiv_2211_02844.kronMul`, `Papers.arxiv_2211_02844.localOp`, `Papers.arxiv_2211_02844.bondOp`, `Papers.arxiv_2211_02844.ketProd`, `Papers.arxiv_2211_02844.pairKet` |
| Sec. 2.2 (Definition 2.3, Theorem 2.4, Theorem 2.5, Remarks 2.6–2.7, ll. 486–616) | `ReverseDuality.lean` (`PaperLib`), `MeasureDuality.lean`, `HamiltonianDuality.lean` | `ProbabilityTheory.IsReverseDualOperator`, `Papers.arxiv_2211_02844.IsCountableReverseDual`, `Papers.arxiv_2211_02844.theo_measure1_countable_semigroup`, `Papers.arxiv_2211_02844.theo_measure2_countable_semigroup`, `Papers.arxiv_2211_02844.theo_measure1_countable_unif`, `Papers.arxiv_2211_02844.theo_measure2_countable_unif`, `Papers.arxiv_2211_02844.commute_of_isCountableReversibleMeasure_of_isCountableReverseDual`, `Papers.arxiv_2211_02844.similarity_of_isReversibleMeasure_of_isReverseDualOperator` |
| Sec. 2.3 (Equations (2.2), (2.12)–(2.17), Remark 2.8, ll. 621–692) | `ReverseDuality.lean` (`PaperLib`), `HamiltonianDuality.lean`, `ShockEvolution.lean` | `Papers.arxiv_2211_02844.diracInner`, `Papers.arxiv_2211_02844.hamiltonianReversed`, `ProbabilityTheory.isReverseDualOperator_iff_generatorHamiltonian`, `ProbabilityTheory.intertwine_iff_generatorHamiltonian`, `Papers.arxiv_2211_02844.ket_exp_neg_smul_eq_sum_of_isReversibleMeasure`, `Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine`, `Papers.arxiv_2211_02844.finrank_span_oneShock` |
| Sec. 2.3.1–2.3.2 (Equations (2.20)–(2.40), ll. 742–874) | `Operators.lean` | `Papers.arxiv_2211_02844.asepJumpRate`, `Papers.arxiv_2211_02844.asepGenerator`, `Papers.arxiv_2211_02844.asepMatrix`, `Papers.arxiv_2211_02844.isMarkovGenerator_asepMatrix`, `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_asepMatrix`, `Papers.arxiv_2211_02844.asepHamiltonian`, `Papers.arxiv_2211_02844.asepHamiltonian_eq_sum_hBulk_hEdge`, `Papers.arxiv_2211_02844.instCurrBulk`, `Papers.arxiv_2211_02844.leftCurr`, `Papers.arxiv_2211_02844.rightCurr`, `Papers.arxiv_2211_02844.stationary_current_eq` |
| Sec. 2.3.3 (Equations (2.41)–(2.50), `N=0` Bernoulli & `N=L` blocking, ll. 884–997) | `BoundaryParams.lean`, `ReverseDuality.lean`, `NShockDuality.lean` | `Papers.arxiv_2211_02844.asepQ`, `Papers.arxiv_2211_02844.asepW`, `Papers.arxiv_2211_02844.kappaPlus`, `Papers.arxiv_2211_02844.kappaMinus`, `Papers.arxiv_2211_02844.InManifoldB`, `Papers.arxiv_2211_02844.InManifoldBM`, `Papers.arxiv_2211_02844.inManifoldB_zero_iff`, `Papers.arxiv_2211_02844.vecMul_asepMatrix_bernoulli_iff`, `Papers.arxiv_2211_02844.vecMul_asepMatrix_reflecting_blocking`, `Papers.arxiv_2211_02844.vecMul_asepMatrix_blocking_of_inManifoldBM` |
| Sec. 2.4 (Definition 2.9, Equations (2.53), (2.56)–(2.61), ll. 1008–1132) | `ShockMeasures.lean` | `Papers.arxiv_2211_02844.ShockConfig`, `Papers.arxiv_2211_02844.shockMeasureVec`, `Papers.arxiv_2211_02844.asepCurrent`, `Papers.arxiv_2211_02844.shockJumpLeft`, `Papers.arxiv_2211_02844.shockJumpRight`, `Papers.arxiv_2211_02844.shockVelocity`, `Papers.arxiv_2211_02844.shockDiffCoeff`, `Papers.arxiv_2211_02844.IsShockStableStep`, `Papers.arxiv_2211_02844.IsShockStable`, `Papers.arxiv_2211_02844.shockVelocity_gt_succ` |
| Sec. 2.5 (Definition 2.10, Remark 2.11, ll. 1168–1247) | `ShockProcess.lean`, `ShockSpectral.lean` | `Papers.arxiv_2211_02844.shockLeftRate`, `Papers.arxiv_2211_02844.shockRightRate`, `Papers.arxiv_2211_02844.shockGen`, `Papers.arxiv_2211_02844.shockMatrix`, `Papers.arxiv_2211_02844.rwGen`, `Papers.arxiv_2211_02844.rwMatrix`, `Papers.arxiv_2211_02844.shockMatrix_one_eq_rwMatrix`, `Papers.arxiv_2211_02844.shockGen_one_eq_rwGen` |
| Sec. 3 (Proposition 3.1, Theorem 3.2, Theorem 3.3, Remark 3.6, Theorem 3.7, Theorem 3.9, ll. 1268–1460) | `ShockProcess.lean`, `ShockSpectral.lean`, `ReverseDuality.lean`, `NShockDuality.lean`, `ShockEvolution.lean` | `Papers.arxiv_2211_02844.shockRevWeight`, `Papers.arxiv_2211_02844.isReversibleMeasure_shockMatrix`, `Papers.arxiv_2211_02844.reverseDual_oneShock_iff`, `Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`, `Papers.arxiv_2211_02844.shockMeasureVec_one_evolution`, `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec1`, `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMode`, `Papers.arxiv_2211_02844.shockMode_ne_zero`, `Papers.arxiv_2211_02844.reverseDual_nShock_iff`, `Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff`, `Papers.arxiv_2211_02844.vecMul_exp_smul_shockMeasureVec`, `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec`, `Papers.arxiv_2211_02844.shockInvDistN_eq_current_ratio` |
| Sec. 4 (Lemma 4.1, Corollary 4.2, Lemma 4.3, Corollary 4.4, closure proofs, ll. 1498–2445) | `ShockProjection.lean`, `ShockMeasures.lean`, `ShockClosure.lean`, `ReverseDuality.lean`, `NShockDuality.lean` | `Papers.arxiv_2211_02844.hBulkMat_mulVec_pairKet_eq_zero_iff`, `Papers.arxiv_2211_02844.hMinusMat_mulVec_eq_smul_iff_of_pos`, `Papers.arxiv_2211_02844.hPlusMat_mulVec_eq_smul_iff_of_pos`, `Papers.arxiv_2211_02844.isEigenvector_boundaryOp_iff_inManifoldB`, `Papers.arxiv_2211_02844.hBulkMat_proj_A_iff`, `Papers.arxiv_2211_02844.hBulkMat_proj_B_iff`, `Papers.arxiv_2211_02844.hBulkMat_proj_C_iff`, `Papers.arxiv_2211_02844.hBulkMat_proj_no_sol_of_zero`, `Papers.arxiv_2211_02844.shockJumpLeft_eq_linear`, `Papers.arxiv_2211_02844.shockJumpRight_eq_linear`, `Papers.arxiv_2211_02844.epsMinus_eq_shockJumpLeft_sub_ell`, `Papers.arxiv_2211_02844.epsPlus_eq_shockJumpRight_sub_r`, `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMeasureVec` |
| App. A (local Pauli matrices, XXZ Hamiltonian similarity, hyperbolic boundary parametrization, ll. 2480–2650) | `XXZChain.lean`, `BoundaryParams.lean` | `Papers.arxiv_2211_02844.pauliX`, `Papers.arxiv_2211_02844.pauliY`, `Papers.arxiv_2211_02844.pauliZ`, `Papers.arxiv_2211_02844.asepHamiltonianC_eq_pauli`, `Papers.arxiv_2211_02844.xxzTransform`, `Papers.arxiv_2211_02844.xxzHamiltonian`, `Papers.arxiv_2211_02844.inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform`, `Papers.arxiv_2211_02844.inManifoldB_hyp_iff`, `Papers.arxiv_2211_02844.inManifoldBM_hyp_iff` |
| App. B (boundary-rate parametrization, shock manifolds, density ordering, ll. 2863–2916) | `BoundaryParams.lean` | `Papers.arxiv_2211_02844.inManifoldB_param_iff`, `Papers.arxiv_2211_02844.inManifoldBM_param_iff`, `Papers.arxiv_2211_02844.alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM`, `Papers.arxiv_2211_02844.shockDensity1_lt_between_of_lt`, `Papers.arxiv_2211_02844.shockDensity1_lt_between_of_gt`, `Papers.arxiv_2211_02844.shockDensity1_between_of_inManifoldBM_one_lt`, `Papers.arxiv_2211_02844.shockDensity1_between_of_inManifoldBM_one_gt` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Probability/MarkovProcess/ReverseDuality.lean` *(PaperLib)* | 991 |
| `Papers/arxiv_2211_02844/LatticeOperators.lean` | 1,052 |
| `Papers/arxiv_2211_02844/BoundaryParams.lean` | 1,480 |
| `Papers/arxiv_2211_02844/Operators.lean` | 1,162 |
| `Papers/arxiv_2211_02844/XXZChain.lean` | 1,438 |
| `Papers/arxiv_2211_02844/MeasureDuality.lean` | 1,321 |
| `Papers/arxiv_2211_02844/HamiltonianDuality.lean` | 962 |
| `Papers/arxiv_2211_02844/ShockMeasures.lean` | 1,042 |
| `Papers/arxiv_2211_02844/ShockProjection.lean` | 1,082 |
| `Papers/arxiv_2211_02844/ShockSpectral.lean` | 1,486 |
| `Papers/arxiv_2211_02844/ShockProcess.lean` | 1,483 |
| `Papers/arxiv_2211_02844/ShockClosure.lean` | 1,350 |
| `Papers/arxiv_2211_02844/ReverseDuality.lean` | 1,232 |
| `Papers/arxiv_2211_02844/NShockDuality.lean` | 1,055 |
| `Papers/arxiv_2211_02844/ShockEvolution.lean` | 1,110 |
| `Papers/arxiv_2211_02844.lean` *(root module)* | 131 |

## Formalization Notes

All sound definitions, lemmas, propositions, theorems, and corollaries of
`main.tex` (`arXiv:2211.02844v1`) are formalized directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. For the 12 source divergences
below (signs, indices, missing hypotheses, domain-boundary conditions, and Equation (3.13)
normalization), the formalization provides both a compiling counterexample theorem under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying all remaining hypotheses of
the source statement and sharp repaired theorem(s), followed by a proof-scope note on Section 4.3.

### 1. Boundary sign divergence in Equation (2.35) (Section 2.3.1, line 836)

1. **Source location**: `main.tex:836`, Equation (2.35), lines
   836–841 (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 836 writes the middle expression for $\tilde{h}^+_{L_+}$
   as $-(w^+_{L_+})^{\mathsf{T}} + (r - \ell)\hat{n}_{L_+}$. Since
   $-(w^+)^{\mathsf{T}} = \begin{pmatrix}\delta & -\beta \\ -\delta & \beta\end{pmatrix}$ and
   $\hat{n} = \begin{pmatrix}0 & 0 \\ 0 & 1\end{pmatrix}$, adding $+(r-\ell)\hat{n}$ yields
   bottom-right entry $\beta + (r - \ell)$, which disagrees with the displayed matrix
   $\begin{pmatrix}\delta & -\beta \\ -\delta & \beta - (r-\ell)\end{pmatrix}$ in lines 838–840
   and fails to cancel the right-end term $+(r-\ell)\hat{n}_{L_+}$ from the telescoping bulk
   gradient sum $\sum_{k=L_-}^{L_+-1}(r-\ell)(\hat{n}_{k+1} - \hat{n}_k)$. The true identity is
   $\tilde{h}^+_{L_+} = -(w^+_{L_+})^{\mathsf{T}} - (r - \ell)\hat{n}_{L_+}$, failing at line
   836 whenever $r \ne \ell$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/Operators.lean`):
   - `Papers.arxiv_2211_02844.erratum_hbp_sign_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/Operators.lean`):
   - `Papers.arxiv_2211_02844.hPlusMat_eq_neg_transpose_sub`
   - `Papers.arxiv_2211_02844.asepHamiltonian_eq_sum_hBulk_hEdge`

### 2. Site-index typo in right boundary instantaneous current $j^+$ (Section 2.3.2, line 868)

1. **Source location**: `main.tex:868`, Equation (2.39) / line 868
   (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 868 defines the right boundary instantaneous current as
   $j^+ = \beta \eta_{L_+} - \delta (1 - \eta_{L_-})$, referencing the left boundary occupation
   $\eta_{L_-}$ instead of $\eta_{L_+}$. Because particle creation at site $L_+$ occurs with rate
   $\delta (1 - \eta_{L_+})$, the discrete continuity identity
   $\mathcal{L}\eta_{L_+} = j_{L_+-1} - j^+$ fails already on $L = 2$ at configuration
   $\eta = (1, 0)$ for $(r, \ell, \alpha, \beta, \gamma, \delta) = (4, 1, 2, 2, 2, 2)$ (where
   $\mathcal{L}\eta_{L_+} = 6$ while $j_{L_+-1} - j^+_{\text{lit}} = 4$). Replacing $\eta_{L_-}$
   by $\eta_{L_+}$ restores discrete continuity and the stationary current equality Equation (2.40).
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/Operators.lean`):
   - `Papers.arxiv_2211_02844.erratum_rightCurr_typo_counterexample`
4. **Sharp repaired declarations and theorems** (`Papers/arxiv_2211_02844/Operators.lean`):
   - `Papers.arxiv_2211_02844.rightCurr`,
     `Papers.arxiv_2211_02844.asepGenerator_occInd_right`,
     `Papers.arxiv_2211_02844.stationary_current_eq`

### 3. Sign divergence in the $\mathcal{B}^M_N$ rate-ratio identity (Appendix B, line 2900)

1. **Source location**: `main.tex:2900`, Appendix B, rate-ratio identity on
   $\mathcal{B}^M_N$, lines 2898–2902 (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: On $\mathcal{B}^M_N$, where
   $\kappa_+(\alpha,\gamma)\kappa_+(\beta,\delta) = q^{2N}$ and
   $\kappa_-(\alpha,\gamma)\kappa_-(\beta,\delta) = q^{-2M}$, Vieta's product formula Equation (2.48)
   gives $\kappa_+(x,y)\kappa_-(x,y) = -y/x$, whence
   $\frac{\gamma\delta}{\alpha\beta} = (\kappa_+(\alpha,\gamma)\kappa_+(\beta,\delta))
   (\kappa_-(\alpha,\gamma)\kappa_-(\beta,\delta)) = q^{2(N-M)}$ and therefore
   $\frac{\alpha\beta}{\gamma\delta} = q^{-2(N-M)}$, not $q^{2(N-M)}$ as written on line 2900.
   At $M = 1, N = 2, r = 4, \ell = 1$ ($q = 2$) with $(\alpha,\beta,\gamma,\delta) =
   (\tfrac{6}{5}, \tfrac{6}{5}, \tfrac{12}{5}, \tfrac{12}{5}) \in \mathcal{B}^1_2$, one has
   $\alpha\beta/(\gamma\delta) = \tfrac{1}{4} = q^{-2} \ne 4 = q^2$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.erratum_bNshockcond5_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM`
   - `Papers.arxiv_2211_02844.inManifoldBM_iff_inManifoldB_and_rateRatio`

### 4. Missing barrier-positivity hypothesis in shock-density ordering (Appendix B, lines 2890–2896)

1. **Source location**: `main.tex:2890`, Appendix B, lines 2890–2896
   (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Lines 2890–2896 deduce $\rho_0 < \rho_1^\star < \rho_1$ (for
   $q > 1$) and $\rho_1 < \rho_1^\star < \rho_0$ (for $q < 1$) from $\rho_\pm \in (0, 1)$,
   $\alpha, \beta, \gamma, \delta > 0$, $\omega_\pm > -\ell$ (when $q > 1$; $> -r$ when $q < 1$),
   and $\mathcal{B}_1$ ($z_1 = q^2 z_0$). In fact $\omega_\pm > -\ell$ only gives
   $-1 < \kappa_-(x, y) < 0$, which is too weak: when $\omega_- = 0$ (which satisfies
   $\omega_- > -\ell$), $z(\rho_1^\star) = \frac{r+\omega_-}{\ell+\omega_-} z_0 = q^2 z_0 = z_1$
   (at $\rho_0 = \tfrac{1}{5}, \rho_1 = \tfrac{1}{2}, r = 4, \ell = 1$, or
   $\rho_0 = \tfrac{4}{5}, \rho_1 = \tfrac{1}{2}, r = 1, \ell = 4$), so $\rho_1^\star = \rho_1$ and
   strict ordering fails. Requiring $0 < \omega_-$ (or restricting to $\mathcal{B}^1_1$, which
   forces $0 < \omega_-$ automatically) yields strict monotonicity.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.erratum_shockDensity_between_lt_counterexample` ($q > 1$)
   - `Papers.arxiv_2211_02844.erratum_shockDensity_between_gt_counterexample` ($q < 1$)
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.shockDensity1_lt_between_of_lt`,
     `Papers.arxiv_2211_02844.shockDensity1_lt_between_of_gt` (assuming $0 < \omega_-$)
   - `Papers.arxiv_2211_02844.barrier_pos_of_inManifoldBM_one`,
     `Papers.arxiv_2211_02844.shockDensity1_between_of_inManifoldBM_one_lt`,
     `Papers.arxiv_2211_02844.shockDensity1_between_of_inManifoldBM_one_gt` (unconditionally on $\mathcal{B}^1_1$)

### 5. Hyperbolic exponent typo in Appendix A (line 2645)

1. **Source location**: `main.tex:2645`, Appendix A, Equation (A.19) /
   line 2645 (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 2645 writes
   $\frac{\alpha\beta}{\gamma\delta} = e^{2(\phi_- + \phi_+ - \psi_- - \psi_-)}$ with $\psi_-$
   repeated twice instead of $\psi_- + \psi_+$. Since $\alpha/\gamma = e^{2(\phi_- - \psi_-)}$
   and $\beta/\delta = e^{2(\phi_+ - \psi_+)}$, the true ratio is
   $e^{2(\phi_- + \phi_+ - \psi_- - \psi_+)}$, contradicting line 2645 whenever $\psi_- \ne \psi_+$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.erratum_hyp_typo_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/BoundaryParams.lean`):
   - `Papers.arxiv_2211_02844.alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp`
   - `Papers.arxiv_2211_02844.inManifoldBM_hyp_iff`

### 6. Truncated upper product limit in $\hat{Q}$ (Appendix A, line 2516)

1. **Source location**: `main.tex:2516`, Appendix A, line 2516
   (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 2516 defines the similarity matrix
   $\hat{Q} := \prod_{k=L_-}^{L_+-1} q^{k \hat{n}_k}$, stopping at $L_+ - 1$ instead of $L_+$.
   Without the right-boundary factor $q^{L_+ \hat{n}_{L_+}}$, the final bulk bond $(L_+-1, L_+)$
   and right boundary terms $\sigma^\pm_{L_+}$ are not rescaled by $q^{\pm L_+}$, so
   $\hat{Q}^{-1} H \hat{Q} \ne H^{\mathrm{XXZ}}$ already on a $2$-site chain $(L_-, L_+) = (0, 1)$
   for $(r, \ell) = (4, 1)$ at off-diagonal entry $((0,1),(1,0))$ ($-4 \ne -2$). Including all
   sites $k \in [L_-, L_+]$ makes $\hat{Q}^{-1} H \hat{Q} = H^{\mathrm{XXZ}}$ exact.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/XXZChain.lean`):
   - `Papers.arxiv_2211_02844.xxzTransformTrunc`,
     `Papers.arxiv_2211_02844.erratum_xxzTransform_limit_counterexample`
4. **Sharp repaired declaration and theorem** (`Papers/arxiv_2211_02844/XXZChain.lean`):
   - `Papers.arxiv_2211_02844.xxzTransform`,
     `Papers.arxiv_2211_02844.inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform`

### 7. Missing boundary-fugacity hypotheses in Corollary 4.4 (Section 4.1, lines 1887–1915)

1. **Source location**: `main.tex:1909`, Corollary 4.4 (boundary eigenvalue
   identities for $\varepsilon_+(\rho_i)$ and $\varepsilon_-(\rho_{i-1})$), lines 1887–1915
   (specifically lines 1909–1913, `arXiv:2211.02844v1`).
2. **Mathematical explanation**: Corollary 4.4 states $\varepsilon_+(\rho_i) = d_i^r - r$
   and $\varepsilon_-(\rho_{i-1}) = d_i^\ell - \ell$ assuming only the bulk shock-stability step
   Equation (2.53) ($z_i = q^2 z_{i-1}$). Because $\varepsilon_-(\rho_{i-1}) = \alpha - \gamma
   z_{i-1}$ and $\varepsilon_+(\rho_i) = \delta - \beta z_i$ depend on $(\alpha,\beta,\gamma,\delta)$
   whereas $d_i^\ell, d_i^r$ depend only on $(r,\ell,\rho_{i-1},\rho_i)$, both identities fail
   without the boundary eigenvector conditions $z_{i-1} = \kappa_+(\alpha,\gamma)^{-1}$ and
   $z_i = \kappa_+(\beta,\delta)$ (explicitly falsified at $(r,\ell,\alpha,\beta,\gamma,\delta,
   \rho_{i-1}, \rho_i) = (4, 1, 1, 1, 1, 1, \tfrac{1}{5}, \tfrac{1}{2})$). By contrast,
   the shock jump-rate identities for $d_i^\ell, d_i^r$ and $d_i^r d_i^\ell = r\ell$ hold unconditionally under Equation (2.53).
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/ShockProjection.lean`):
   - `Papers.arxiv_2211_02844.erratum_cor_shockjumprates_eps_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/ShockProjection.lean` and `ShockMeasures.lean`):
   - `Papers.arxiv_2211_02844.epsMinus_eq_shockJumpLeft_sub_ell`,
     `Papers.arxiv_2211_02844.epsPlus_eq_shockJumpRight_sub_r`
   - `Papers.arxiv_2211_02844.shockJumpLeft_eq_ell_ratio`,
     `Papers.arxiv_2211_02844.shockJumpLeft_eq_r_ratio`,
     `Papers.arxiv_2211_02844.shockJumpLeft_eq_linear`,
     `Papers.arxiv_2211_02844.shockJumpRight_eq_ell_ratio`,
     `Papers.arxiv_2211_02844.shockJumpRight_eq_r_ratio`,
     `Papers.arxiv_2211_02844.shockJumpRight_eq_linear`,
     `Papers.arxiv_2211_02844.shockJumpRight_mul_shockJumpLeft`

### 8. Missing nonvanishing and non-proportionality hypotheses in Lemma 4.3 (Section 4.1, lines 1694–1770)

1. **Source location**: `main.tex:1767`, Lemma 4.3,
   part `(i)` (`main.tex:1694`, lines 1694–1743) and part `(iii)`
   (lines 1767–1770), together with Equation (4.5) (`main.tex:1527`,
   `arXiv:2211.02844v1`).
2. **Mathematical explanation**:
   - In part `(iii)`, the source claims that if $a_0 a_1 = 0$ or $\tilde{a}_0 \tilde{a}_1 = 0$,
     none of the projection equations `(A)`, `(B)`, `(C)` admit a solution for positive rates and
     $r \ne \ell$. In projection `(C)`, if $a \ne 0$, $\tilde{a} \ne 0$, and $a, \tilde{a}$ are
     linearly dependent ($\Delta(a,\tilde{a}) = 0$), e.g. $|a\rangle = (1, 0)$ and
     $|\tilde{a}\rangle = (2, 0)$ with $|c\rangle = |\tilde{c}\rangle = (0, 1)$, then all
     coefficients in `(C)` vanish and $h|a\tilde{a}\rangle = 0 = 0|a\tilde{a}\rangle -
     0|\tilde{c}\tilde{a}\rangle - 0|ac\rangle$ holds trivially even though $a_0 a_1 = 0$,
     $\Delta(a, \tilde{c}) \ne 0$, $\Delta(\tilde{a}, c) \ne 0$, and $0 < r \ne \ell$.
   - Likewise, part `(i)` states `(A)` and `(B)` using $d(a^{(1)}, \tilde{a}^{(1)})$ and
     $d(\tilde{a}^{(2)}, a^{(2)})$, which Equation (4.5) defines only for linearly independent
     vectors ($\Delta(a^{(i)}, \tilde{a}^{(i)}) \ne 0$). Explicitly requiring
     $\Delta(a, \tilde{a}) \ne 0$ in `hBulkMat_proj_A_iff`, `hBulkMat_proj_B_iff`, and
     `hBulkMat_proj_no_sol_of_zero` (together with $a \ne 0, \tilde{a} \ne 0$ in part `(iii)`)
     eliminates division by zero and repairs part `(iii)`.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/ShockProjection.lean`):
   - `Papers.arxiv_2211_02844.erratum_lem_hbulk_part_iii_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/ShockProjection.lean`):
   - `Papers.arxiv_2211_02844.hBulkMat_proj_A_iff`, `Papers.arxiv_2211_02844.hBulkMat_proj_B_iff`
   - `Papers.arxiv_2211_02844.hBulkMat_proj_no_sol_of_zero`

### 9. Missing $d_1^{-1}$ factor in single-shock mode expansion Equation (3.6) (Section 3, lines 1340–1341)

1. **Source location**: `main.tex:1340`, Theorem 3.3, Equation (3.6), lines 1339–1341
   (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 1341 writes the spectral normalization in the mode sum for
   $P(y, t \mid x, 0)$ as $\frac{w}{\varepsilon_p}$ instead of $\frac{w}{d_1 \varepsilon_p}$.
   In the mode norm identity $\mathcal{N}_p = \sum_{y=0}^{L-1} \psi_p(y)^2 =
   \frac{L}{2} \frac{d_1}{w} \varepsilon_p$, inverting $\mathcal{N}_p$ introduces $d_1^{-1}$.
   At $L = 2, d^\ell_1 = \tfrac{1}{2}, d^r_1 = 2$ ($d_1 = 2, w = 1$), $x = y = 0, t = 0$, the
   literal formula Equation (3.6) gives $\frac{1}{5} + \frac{2^2}{5/2} = \frac{9}{5} \ne 1 =
   P(0, 0 \mid 0, 0)$. Restoring $d_1^{-1}$ gives exact equality with $\exp(t Q)_{x,y}$ for all
   $t \in \mathbb{R}$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/ShockSpectral.lean`):
   - `Papers.arxiv_2211_02844.erratum_condprobrw_missing_inv_counterexample`
4. **Sharp repaired declaration and theorems** (`Papers/arxiv_2211_02844/ShockSpectral.lean` and `ShockEvolution.lean`):
   - `Papers.arxiv_2211_02844.rwTransitionProb`, `Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`
   - `Papers.arxiv_2211_02844.shockMeasureVec_one_evolution`

### 10. Removable $0 / 0$ degeneracy at $d_1 = 1$ in Equations (3.6) and (3.9) (Section 3, lines 1339 & 1359)

1. **Source location**: `main.tex:1339` and
   `main.tex:1359`, Theorem 3.3, Equations (3.6) (line 1339) and (3.9) (line 1359, `arXiv:2211.02844v1`).
2. **Mathematical explanation**: Both equations write the stationary normalization factor as
   $\frac{d_1^2 - 1}{d_1^{2L} - 1}$ without guarding $d_1 \ne 1$. Even though the assumptions of
   Theorem 3.2 enforce $q \ne 1$, the single-shock random walk can still be symmetric
   ($d_1 = 1$, i.e. $d^\ell_1 = d^r_1$, realized e.g. at $(r, \ell, \alpha, \beta, \gamma, \delta,
   \rho_1) = (4, 1, 2, 2, 2, 2, \tfrac{2}{3})$ where $\rho_0 = \tfrac{1}{3}, \rho_1 = \tfrac{2}{3},
   d^\ell_1 = d^r_1 = 2$, witnessed in `Papers.arxiv_2211_02844.shockEvolution_witness_one_eq_one`).
   At $d_1 = 1$, the unguarded ratio evaluates to $0/0$ ($0$ under totalized real division) rather
   than the uniform stationary distribution $1/L$. Defining the stationary law via $(\sum_{z=0}^{L-1}
   d_1^{2z})^{-1} d_1^{2y}$ handles both $d_1 \ne 1$ and $d_1 = 1$ uniformly.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/ShockSpectral.lean`):
   - `Papers.arxiv_2211_02844.erratum_condprobrw_d1_one_counterexample`
4. **Sharp repaired declarations and theorems** (`Papers/arxiv_2211_02844/ShockSpectral.lean` and `ShockEvolution.lean`):
   - `Papers.arxiv_2211_02844.rwRevDist`, `Papers.arxiv_2211_02844.rwRevDist_eq_of_ne_one`,
     `Papers.arxiv_2211_02844.rwRevDist_one`
   - `Papers.arxiv_2211_02844.shockInvDist1`, `Papers.arxiv_2211_02844.shockInvDist1_eq_of_ne_one`,
     `Papers.arxiv_2211_02844.shockInvDist1_eq_one`

### 11. Failure of backward implication of Theorem 3.7 at $N = L$ and at boundary bulk densities $\rho_j \in \{0, 1\}$ for $N \ge 2$ (Section 3, lines 1400–1425 & line 1216)

1. **Source location**: `main.tex:1413`, Theorem 3.7
   (lines 1400–1425, referencing Definition 2.10 at
   `main.tex:1216`, which allows $\rho_i \in [0, 1]$,
   `arXiv:2211.02844v1`).
2. **Mathematical explanation**: Theorem 3.7 asserts $R W = Q^{\mathsf{T}} R$
   if and only if bulk shock stability `(i)` and $\mathcal{B}^1_N$ `(ii)` hold for $1 \le N \le L$
   and parameters $\rho_0,\dots,\rho_N$. While the forward direction holds for all $1 \le N \le L$,
   the backward `iff` fails in two ways without restricting to $1 \le N < L$ and interior distinct
   bulk densities $0 < \rho_j < 1$, $\rho_{i+1} \ne \rho_i$:
   - *Singleton boundary $N = L$*: when $N = L$, `ShockConfig L L` is `Unique`, so $Q = 0$
     identically and $\mu^{\mathbf{x}} = \bigotimes_{k=0}^{L-1} |\rho^\star_{k+1}\rangle$ is
     independent of $\rho_0,\dots,\rho_L$. Thus $R W = Q^{\mathsf{T}} R \iff W^{\mathsf{T}} |\mu\rangle = 0$
     reduces solely to $\frac{\alpha\beta}{\gamma\delta} = q^{-2(L-1)}$, holding at $L = N = 2$,
     $(r,\ell,\alpha,\beta,\gamma,\delta) = (4, 1, 2, \tfrac{1}{2}, 2, 2)$ with $\rho_0 = \rho'_0 = \rho_- = \tfrac{1}{3}$ both while $\mathcal{B}_2$ /
     $\mathcal{B}^1_2$ fail ($\kappa_+(4,1,2,2)\kappa_+(4,1,\tfrac{1}{2},2) = 9 + \sqrt{97} \ne 16$, e.g. at $\rho = (\tfrac{1}{3}, \tfrac{2}{3}, \tfrac{8}{9})$) and while bulk shock stability fails (e.g.
     $\rho' = (\tfrac{1}{3}, \tfrac{1}{2}, \tfrac{8}{9})$).
   - *Degenerate bulk density $\rho_j \in \{0, 1\}$ for $1 \le N < L, N \ge 2$*: Definition 2.10
     (line 1216) allows $\rho_j \in [0, 1]$ (and $\rho_{i+1} \ne \rho_i$ is needed for $d_i^\ell,
     d_i^r$ in Equations (2.57)–(2.58) to have nonzero denominators). At $L = 3, N = 2$,
     $(r,\ell,\alpha,\beta,\gamma,\delta) = (4, 1, 2, 2, 2, 2)$ with $\rho = (\tfrac{1}{3},
     \tfrac{2}{3}, 1)$, every $\rho_j \in [0, 1]$ is distinct, $d^\ell_1 = d^r_1 = 2 > 0$,
     $d^\ell_2 = 2 > 0$, $d^r_2 = 0$, $Q$ is a valid Markov generator, and $d_2 =
     \sqrt{d^r_2 / d^\ell_2} = 0$. Because $x_2 \ge 1$ for every ordered configuration
     $(x_1, x_2) \in \mathrm{ShockConfig}(3, 2)$ ($0 \le x_1 < x_2 < 3$), $\pi(\mathbf{x}) =
     d_1^{2 x_1} d_2^{2 x_2} = 0$ for all $\mathbf{x}$, collapsing $R = 0$ so $R W = 0 = Q^{\mathsf{T}} R$
     holds trivially even though neither `IsShockStable` ($\rho_2 = 1 \notin (0, 1)$) nor
     $\mathcal{B}^1_2$ ($\kappa_+(\alpha,\gamma)\kappa_+(\beta,\delta) = 4 \ne 16 = q^4$) holds.
     (By contrast, when $N = 1$, $x_1 = 0$ has $d_1^0 = 1$, so `reverseDual_oneShock_iff` needs no
     restriction on $\rho_1$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2211_02844/NShockDuality.lean`):
   - `Papers.arxiv_2211_02844.erratum_trdNshock_eq_len_counterexample` ($N = L = 2$)
   - `Papers.arxiv_2211_02844.erratum_trdNshock_boundary_density_counterexample` ($L = 3, N = 2, \rho_2 = 1$)
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/NShockDuality.lean` and `ShockClosure.lean`):
   - `Papers.arxiv_2211_02844.reverseDual_nShock_iff` (sharp `iff` for $1 \le N < L$ with $0 < \rho_j < 1$ and
     $\rho_{i+1} \ne \rho_i$)
   - `Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff` (exact `N = L` characterization)
   - `Papers.arxiv_2211_02844.isReverseDualOperator_nShock_of_isShockStable` (forward direction for all $1 \le N \le L$)

### 12. Unbound variables, shifted boundary current $j_1$, and doubled exponents in Equation (3.13) (Section 3, lines 1457–1460)

1. **Source location**: `main.tex:1458`, Theorem 3.9, Equation (3.13), lines 1457–1460
   (`arXiv:2211.02844v1`).
2. **Mathematical explanation**: Line 1458 writes the unnormalized stationary $N$-shock mixture as
   $\tilde{\mu}^\ast_N = \frac{j_N^{2y_N}}{j_1^{2y_1}} \sum_{\mathbf{y}} \prod_{i=1}^{N-1}
   j_i^{2(y_i - y_{i+1})} \mu^{\mathbf{y}}$. This expression has three issues: (a) $y_1, y_N$
   appear unbound outside $\sum_{\mathbf{y}}$; (b) the left-boundary denominator uses $j_1$
   instead of $j_0 = j(\rho_0)$, omitting $j(\rho_0)$ altogether; and (c) every exponent is
   erroneously multiplied by $2$ (since $d_i^2 = d_i^r / d_i^\ell = j(\rho_i) / j(\rho_{i-1})$,
   the reversible weight Equation (3.1) is $\prod_{i=1}^N d_i^{2 y_i} =
   \prod_{i=1}^N (j(\rho_i)/j(\rho_{i-1}))^{y_i}$, not squared). Telescoping gives the exact
   weight $j(\rho_0)^{-y_1} \bigl(\prod_{i=1}^{N-1} j(\rho_i)^{y_i - y_{i+1}}\bigr)
   j(\rho_N)^{y_N}$, which differs from the literal Equation (3.13) weight (even with the
   prefactor moved inside the sum) already at $N = 2, L = 3$, $\rho = (\tfrac{1}{5}, \tfrac{1}{2},
   \tfrac{4}{5})$, $\mathbf{x} = (1, 2)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2211_02844/ShockEvolution.lean`):
   - `Papers.arxiv_2211_02844.erratum_invmeasN_counterexample`
4. **Sharp repaired theorems** (`Papers/arxiv_2211_02844/ShockProcess.lean` and `ShockEvolution.lean`):
   - `Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio`
   - `Papers.arxiv_2211_02844.shockInvDistN_eq_current_ratio`

### Proof-Scope Note: $L = 2$ non-stationarity of $\mu^0$ in Section 4.3

In Section 4.3 (`main.tex:2044`, lines 2033–2115,
`arXiv:2211.02844v1`), the proof of Theorem 3.2 invokes non-stationarity of the boundary shock
measure $\mu^{L_-}$ to rule out $d_1 = 0$. For $L = 2$, at
$(r,\ell,\alpha,\beta,\gamma,\delta,\rho_1) = (4,1,1,1,1,4,\tfrac{4}{5})$ one can have
$\mu^0 W = 0$ even though $\rho_1 \ne \rho_0$, whereas for $L \ge 3$ one has $\mu^0 W \ne 0$
unconditionally (`Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero`).
Because `d_1 = 0` occurs only when $\rho_1 \notin (0, 1)$ or $\rho_1 = \rho_0$, and outside
$(0, 1) \setminus \{\rho_0\}$ non-stationarity holds for all $L \ge 2$
(`Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem`), Theorem
3.2 itself (`Papers.arxiv_2211_02844.reverseDual_oneShock_iff`) holds
unconditionally for all $L \ge 2$ and all $\rho_1 \in \mathbb{R}$.
