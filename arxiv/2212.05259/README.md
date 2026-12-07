# Formalization of `arXiv:2212.05259v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Sinha, S. P. Nandanoori, and D. A. Barajas-Solano, *"Online Real-time Learning of Dynamical Systems from Noisy Streaming Data: A Koopman Operator Approach"*, `arXiv:2212.05259v2` (2022).

## Formalization Notes

All citations refer to the compiled source `subhrajit_online_identification.tex` (`arXiv:2212.05259v2`). Note that lines 61–84 share a single `theorem` counter across Definitions 1–3, Proposition 4, Theorem 5, and Remark 6.

### Note

#### 1. Robust Koopman Minimax Equivalence (Section 3.2, Theorem 5, Eqs. (8)–(9), lines 321–405)

**Compiled statements**:
Theorem 5 (lines 321–331) states that for a compact uncertainty set $\mathcal{U} \subset \mathbb{R}^{K \times K}$, the min-max problem (Eq. (8))
$$\min_{\mathbf{K}} \max_{\delta\mathbf{G}, \delta\mathbf{A} \in \mathcal{U}} \|(\mathbf{G} + \delta\mathbf{G})\mathbf{K} - (\mathbf{A} + \delta\mathbf{A})\|_F \qquad (8)$$
is equivalent to Eq. (9),
$$\min_{\mathbf{K}} \|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda \|\mathbf{K}\|_F \qquad (9)$$
for a noise-dependent constant $\lambda > 0$. In the proof (lines 332–405):
1. Eq. (10) (line 346) writes $\operatorname{vec}((\mathbf{G} + \delta\mathbf{G})\mathbf{K})$ as $[(\mathbf{G} + \delta\mathbf{G}) \otimes I_K]\mathcal{K}$ alongside the column-major vectorization convention $\mathcal{M} = [m_{1,1},\dots,m_{K,1},\dots,m_{K,K}]^\top$ (line 335).
2. Lines 373–396 substitute an unconstrained rank-one perturbation in $\mathbb{R}^{K^2 \times K^2}$ for $\delta\hat{\mathbf{G}} = \delta\mathbf{G} \otimes I_K$ and deduce Eq. (16) (line 401): $r = \min_{\mathbf{K}} \|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\sqrt{\|\mathbf{K}\|_F^2 + K}$.
3. Lines 403–404 conclude that because $K$ is constant, the $\mathbf{K}$ minimizing $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\sqrt{\|\mathbf{K}\|_F^2 + K}$ is the same $\mathbf{K}$ minimizing $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\|\mathbf{K}\|_F$.

**Mathematical discrepancy**:
- **Kronecker factor order**: Under column-major vectorization (`Matrix.vec`), $\operatorname{vec}(\mathbf{M}\mathbf{K}) = (I_K \otimes \mathbf{M})\operatorname{vec}(\mathbf{K})$, whereas $(\mathbf{M} \otimes I_K)\operatorname{vec}(\mathbf{K}) = \operatorname{vec}(\mathbf{K}\mathbf{M}^\top)$.
- **Non-equivalence between Eq. (16) and Eq. (9)**: Since $t \mapsto \sqrt{t^2 + K}$ is not an affine function of $t$, the minimizers of $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\sqrt{\|\mathbf{K}\|_F^2 + K}$ and $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\|\mathbf{K}\|_F$ generally differ for every $K \ge 1$ and $\lambda > 0$.
- **Non-equivalence of Eq. (8) and Eq. (9) for $K \ge 2$**: Even on a positive-radius compact Frobenius ball $\mathcal{U} = \{M : \|M\|_F \le r\}$ ($r > 0$), no noise-dependent constant $\lambda > 0$ yields equivalent minimizers between Eq. (8) and Eq. (9) across data pairs $(\mathbf{G}, \mathbf{A})$ in dimension $K \ge 2$: for $\mathbf{G} = I_2$ and $r = 11/10$, every choice $\lambda > 1$ fails at $\mathbf{A} = I_2$ (where $\mathbf{K} = 0$ uniquely minimizes Eq. (9) while $\mathbf{K} = I_2$ achieves a strictly smaller worst-case residual in Eq. (8)), and every choice $0 < \lambda \le 1$ fails at the rank-one matrix $\mathbf{A} = E_{1,1}$ (where $\mathbf{K} = E_{1,1}$ minimizes Eq. (9) while $\mathbf{K} = 0$ achieves a strictly smaller worst-case residual in Eq. (8)).

**Compiling Lean counterexamples** (in [`RobustMinimaxEquivalence.lean`](Papers/arxiv_2212_05259/RobustMinimaxEquivalence.lean)):
- `errata_vec_mul_kronecker_order`: concrete $2 \times 2$ matrices `G`, `Kmat` with `(G ⊗ₖ 1) *ᵥ Kmat.vec ≠ (G * Kmat).vec`.
- `errata_soc_not_equiv_l1_fin_one`: on `Matrix (Fin 1) (Fin 1) ℝ` with $\mathbf{G} = 1$, $\mathbf{A} = 1$, $\lambda = 3/2$, $\mathbf{K} = 0$ is the unique global minimizer of Eq. (9), whereas $\mathbf{K} = \frac{3}{4} I_1$ gives strictly smaller $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\sqrt{\|\mathbf{K}\|_F^2 + 1}$ (Eq. (16)).
- `errata_soc_not_equiv_l1_fin_two`: on `Matrix (Fin 2) (Fin 2) ℝ` with $\mathbf{G} = 1$, $\mathbf{A} = 1$, $\lambda = 11/10$, $\mathbf{K} = 0$ is the unique global minimizer of Eq. (9), whereas $\mathbf{K} = I_2$ gives strictly smaller $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\sqrt{\|\mathbf{K}\|_F^2 + 2}$ (Eq. (16)).
- `errata_indep_frob_ball_not_equiv_forall_lam_fin_two`: on `Matrix (Fin 2) (Fin 2) ℝ` with $\mathbf{G} = I_2$ and the positive-radius compact Frobenius ball $\mathcal{U} = \{M : \|M\|_F \le 11/10\}$, for **every** $\lambda > 0$ there exists a matrix $\mathbf{A}$ and matrices `K_l1`, `K_rob` such that `K_l1` globally minimizes Eq. (9) while `K_rob` achieves a strictly smaller worst-case residual in Eq. (8) than `K_l1` (so `K_l1` fails to minimize Eq. (8)).
- `errata_indep_frob_ball_not_equiv_fin_two` & `errata_joint_frob_ball_not_equiv_fin_two`: explicit matched-radius specializations ($\lambda = 11/10$) on `Matrix (Fin 2) (Fin 2) ℝ` with $\mathbf{G} = I_2$, $\mathbf{A} = I_2$ over both the independent Frobenius ball $\{M : \|M\|_F \le 11/10\}$ and the joint Frobenius ball $\{\|\delta\mathbf{G}\|_F^2 + \|\delta\mathbf{A}\|_F^2 \le (11/10)^2\}$.

**Amended statements proved in `RobustMinimaxEquivalence.lean`**:
1. `vec_mul_eq_one_kronecker_mulVec`: exact identity `(M * Kmat).vec = (1 ⊗ₖ M) *ᵥ Kmat.vec`.
2. `sSup_robustResidual_le`, `iInf_robustResidual_le_iInf_l1_add`, `sSup_edmdRobustResidual_le`, & `iInf_edmdRobustResidual_le_iInf_l1_add`: for any nonempty Frobenius-bounded $\mathcal{U}$ (and specifically Proposition 4's linearized uncertainty set `edmdUncertaintySet Ψ x Δ` with noise bound `edmdNoiseBound Ψ x Λ`), Eq. (9) (plus the perturbation bound) is a globally valid upper-bound surrogate for the worst-case robust residual in Eq. (8).
3. `elGhaouiLebret_vector_isGreatest` & `elGhaouiLebret_blockVec_isGreatest`: exact El Ghaoui–Lebret second-order cone minimax characterizations with $\sqrt{\|k\|_2^2 + 1}$ (vector least squares) and $\sqrt{\|\mathbf{K}\|_F^2 + K}$ (Eq. (16), unstructured block perturbations).
4. `isGreatest_robustResidual_fin_one` & `isMinOn_robustResidual_iff_l1_fin_one`: for $K = 1$ and the Frobenius ball $\mathcal{U} = \{M : \|M\|_F \le \lambda\}$, the worst-case residual in Eq. (8) equals $\|\mathbf{G}\mathbf{K} - \mathbf{A}\|_F + \lambda\|\mathbf{K}\|_F + \lambda$ and minimizers coincide identically with Eq. (9).

### Formalization Notes

- **Section 2 (`TransferOperators.lean`)**: Eq. (1) (line 216) writes $T : X \subset \mathbb{R}^N \to Z$ while defining $\mathbb{P} : \mathcal{M}(X) \to \mathcal{M}(X)$; we formalize self-maps $T : X \to X$ and forward-invariant $C^1$ compact Euclidean subsets (`MapsTo T S S`, `ContDiffOn ℝ 1 T S`).
- **Section 3 (`RobustEDMD.lean`, Proposition 4 & Eqs. (5)–(7))**: Lines 286 and 300–310 switch notationally between $\mathbb{C}^{K \times K}$ and $\mathbb{R}^{K \times K}$, write $z_i$ for $x_i$, sum $1 \dots M$ vs $1 \dots M-1$, and write $\Psi^\top(x_i)\delta x_i \Psi'(x_i)$ for the rank-1 outer product $\Psi(x_i)^\top (D\Psi(x_i)\,\delta x_i)$ of Eq. (6). The formalization uses real matrices over `ℝ`, exact `Fin (M - 1)` indexing matching Eqs. (5)–(6), and the Fréchet derivative `fderiv ℝ Ψ`.
- **Section 4 (`OnlineLearning.lean`, Eq. (17))**: Eq. (17) (line 413) presents $\mathbf{K} = (\mathbf{G} + \lambda I)^{-1}\mathbf{A}$ as an alternative closed-form ridge estimator (`ridgeKoopman`), which `OnlineLearning.lean` characterizes as the unique global minimizer of the squared-Frobenius data-space Tikhonov objective $\|\Psi(X_M)\mathbf{K} - \Psi(Y_M)\|_F^2 + \lambda\|\mathbf{K}\|_F^2$ (`isLeast_matrixTikhonovObj`).
- **Section 4.1 (`OnlineLearning.lean`, Remark 6)**: Remark 6 (line 509) refers to the initialization parameter $\lambda$ from line 505 as $\delta$; initializing with $\hat{\mathbf{G}}_0 = \lambda I_K$ makes Algorithm 1 agree identically with the batch closed-form solution for every $M \ge 0$.

## Source & Attribution

- **Title**: *Online Real-time Learning of Dynamical Systems from Noisy Streaming Data: A Koopman Operator Approach*
- **Author(s)**: S. Sinha, Sai P. Nandanoori, David Barajas-Solano
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.05259 (`arXiv:2212.05259v2`); arXiv math.DS (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Sections**: All formal mathematical definitions, derivations, propositions, theorems, and algorithms in Sections 2, 3, and 4 of `subhrajit_online_identification.tex` (`arXiv:2212.05259v2`) are formalized inside `namespace Papers.arxiv_2212_05259`. Note that in `subhrajit_online_identification.tex`, Definitions 1–3, Proposition 4, Theorem 5, and Remark 6 share a single `theorem` counter.
- **Empirical Simulation Section**: Section 5 (*Simulation Results*: Van der Pol oscillator, IEEE 68-bus PMU network, and coupled oscillator scalability plots) consists of numerical experiments rather than mathematical theorems or proofs and is therefore not formalized.
- **Statement Discrepancies**: As documented in `## Formalization Notes` and proved in `RobustMinimaxEquivalence.lean`, Theorem 5 (Eqs. (8)–(9)) in `arXiv:2212.05259v2` admits counterexamples in its stated general equivalence; `RobustMinimaxEquivalence.lean` provides both the compiling counterexamples on non-degenerate positive-radius uncertainty balls for arbitrary $\lambda > 0$ and the sharp amended formulations (end-to-end EDMD Frobenius upper bound, El Ghaoui–Lebret second-order cone identities, and exact $K = 1$ equivalence).

## Section-to-Module Map

| Source Section (`subhrajit_online_identification.tex`) | Lean Module | Main Content |
|:--- |:--- |:--- |
| Section 2, Defs. 1–3 (L210–244) | [`TransferOperators.lean`](Papers/arxiv_2212_05259/TransferOperators.lean) | Discrete trajectories, $C^1$ Euclidean restrictions, Perron–Frobenius operators (`perronFrobeniusComplex`, `perronFrobeniusMeasure`), Dirac kernel representation, Krylov–Bogoliubov invariant measures, Koopman operator on invariant subspaces, P-F/Koopman duality, $L^2$ invariance, and `cubicRadialContraction` witness. |
| Section 3.1 & 3.2, Prop. 4 (L246–312) | [`RobustEDMD.lean`](Papers/arxiv_2212_05259/RobustEDMD.lean) | EDMD data/Gram/cross matrices (`edmdGram`, `edmdCross`), Frobenius least-squares minimization by `G.pinv * A`, noisy perturbations (`edmdPerturbedGram`, `edmdPerturbedCross`), Fréchet linearization, Frobenius norm bounds, compactness of $\mathcal{U}$ (`isCompact_edmdUncertaintySet`), $O(\Lambda^2)$ / $o(\Lambda)$ Taylor remainder bounds, and `quadDictionary` witness. |
| Section 3.2, Thm. 5 & Eqs. (8)–(9) (L321–405) | [`RobustMinimaxEquivalence.lean`](Papers/arxiv_2212_05259/RobustMinimaxEquivalence.lean) | Column-major vectorization & Kronecker identities (`vec_mul_eq_one_kronecker_mulVec`), sound Frobenius upper bound (`sSup_robustResidual_le`, `sSup_edmdRobustResidual_le`), exact El Ghaoui–Lebret SOC minimax theorems (`elGhaouiLebret_vector_isGreatest`, `elGhaouiLebret_blockVec_isGreatest`), exact $K = 1$ equivalence (`isMinOn_robustResidual_iff_l1_fin_one`), and compiling formalization notes counterexamples. |
| Section 4, Eq. (17), Remark 6 & Algorithm 1 (L409–533) | [`OnlineLearning.lean`](Papers/arxiv_2212_05259/OnlineLearning.lean) | Closed-form ridge Koopman operator `ridgeKoopman` (Eq. 17), universal `PosDef` & data-space Tikhonov optimality (`isLeast_matrixTikhonovObj`), Sherman–Morrison rank-1 update (`inv_batchDampedGram_succ`, Eq. 25), RLS innovation update (`ridgeKoopman_succ_innovation`), and Algorithm 1 loop invariant (`rrEdmdRun_correct`). |
| Umbrella export | [`../arxiv_2212_05259.lean`](Papers/arxiv_2212_05259/) | Re-exports all four modules in `Papers.arxiv_2212_05259`. |

## Canonical Mathematical Infrastructure

The formalization builds directly on shared carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`, including:

- `PaperLib.Dynamics.Semigroup.Koopman` (`discreteKoopmanOp`, `discreteKoopmanLinearMap`, `HasBoundedKoopmanPullback`)
- `PaperLib.MeasureTheory.VectorMeasure.BoundedVariation` (`HasBoundedVariation`)
- `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.IsLeastSquaresSol`, `Matrix.tikhonovObjective`, `Matrix.tikhonovMatrix`, `Matrix.posDef_conjTranspose_mul_self_add_smul_one`, `Matrix.isLeast_tikhonovObjective`, `Matrix.tikhonovObjective_eq_iff`, `Matrix.existsUnique_isLeastSquaresSol_norm_eq`)
- `PaperLib.LinearAlgebra.Matrix.Woodbury` (`Matrix.PosDef.inv_add_vecMulVec_self_star`, `Matrix.sherman_morrison_inv_of_isUnit`)
- `PaperLib.LinearAlgebra.Matrix.Kronecker` and `Mathlib.LinearAlgebra.Matrix.Vec` (`Matrix.vec`, `Matrix.vec_mul_eq_mulVec`, `Matrix.kronecker_mulVec_vec`)
- `Mathlib.Analysis.Matrix.Normed`, `TauCeti.Analysis.Matrix.Frobenius`, and `PaperLib.Analysis.Matrix.OperatorNormFrobenius` (`Matrix.Norms.Frobenius`, `Matrix.frobenius_norm_mul`, `Matrix.frobenius_norm_one`)
