# Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, state-transition matrix criteria, Lyapunov characterizations, robust LMI stabilization theorem, and numerical validation example from `ss.tex` (`arXiv:2208.01414v3`).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered when formalizing compiled LaTeX source `ss.tex` (*Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems*, Tianliang Zhang, Feiqi Deng, Peng Shi, `arXiv:2208.01414v3`, 2022-08-02). Each entry cites the exact compiled source location, provides a compiling Lean 4 counterexample on genuine `Plant` / `productNoise` carriers satisfying all standing assumptions of the paper, and points to the corresponding amended Lean theorem in `Papers.arxiv_2208_01414`.

---

### 1. Lemma 3.3 (`ss.tex:523, 525`): Frozen Time Subscript in `\bar{\phi}_{l,k}`

- **Compiled source**: In Lemma 3.3 (`ss.tex:523, 525`), the third and fourth block rows of `\bar{\phi}_{l,k}` print the fixed-time matrix `\bar{\mathcal{C}}_{1,k}` instead of the step-matched matrix `\bar{\mathcal{C}}_{1,l-1}` (contrast `ss.tex:538–539`, where `\bar{\psi}_{l,k}` uses `\bar{\mathcal{C}}_{1,k}`, and Section 4 `ss.tex:738–739`, where `\bar{\varphi}_{k,0}` uses `\bar{\mathcal{C}}_{1,k-1}`).
- **Note**: For time-varying weights `R_k`, `\bar{\mathcal{C}}_{1,k} = \bar{R}_{k+1}^{1/2} \mathcal{C}_1 \bar{R}_k^{-1/2}` genuinely depends on the step index `k`. Using `\bar{\mathcal{C}}_{1,k}` at subsequent steps `l - 1 > k` breaks Lemma 3.4 (`(I_{4^{l-k}} \otimes \bar{R}_l^{1/2}) \phi_{l,k} = \bar{\phi}_{l,k} \bar{R}_k^{1/2}`).
- **Counterexamples**: On `n = 1`, `T = 2`, `C_1 = 1` (all other plant matrices zero), `R = [1, 1, 4 I_1]`:
  - `Papers.arxiv_2208_01414.exists_normC₁_step_ne` (`Papers/arxiv_2208_01414/Section5Witnesses.lean`) proves `normC₁ ... 0 ≠ normC₁ ... 1`.
  - `Papers.arxiv_2208_01414.exists_frozen_phiBar_intertwine_failure` (`Papers/arxiv_2208_01414/Section5Witnesses.lean`) proves that freezing the third and fourth blocks at `normC₁ ... 0` yields a counterexample to Lemma 3.4 at `(l, k) = (2, 0)`.
- **Formalized statement**: `Papers.arxiv_2208_01414.normC₁`, `Papers.arxiv_2208_01414.phiBarBlock`, `Papers.arxiv_2208_01414.phiBarSTM`, and Lemmas 3.4–3.5 (`Papers/arxiv_2208_01414/NormalizedSTM.lean`) use the step-consistent index `k + m` (`l - 1`).

---

### 2. Theorem 3.1 (`ss.tex:590–646`): Full-Space `2n × 2n` Bounds vs. `E₁`-Projected Initial States

- **Compiled source**: Theorem 3.1 asserts equivalence between `(a)` finite-time stabilizability of the LDMFS system (with initial state `\tilde{x}_0 = [\xi', 0]' = E_1 \xi`, `\hat{x}_0 = 0`) and `(b)`–`(f)` full-space `2n × 2n` STM and covariance bounds for arbitrary `\tilde{x}_0 \in \mathbb{R}^{2n}`.
- **Note**: Conditions `(b)`–`(f)` are sufficient for `(a)` and exact for full-space finite-time stability of the augmented system (`\tilde{x}_0 \in \mathbb{R}^{2n}`), whereas `(a) ⇒ (b)` fails for the LDMFS system because `E[x_k' R_k x_k]` only constrains initial vectors of the form `[\xi', 0]'`.
- **Counterexamples**: On `n = 1`, `T = 1`, `ε₁ = ε₂ = 1`, `ᾱ = 1/2`, `R_0 = R_1 = I_1`, and `A_1 = 2`, `A_2 = -2` (all other matrices zero), `x_1 = 0` identically for every deterministic `x_0 = \xi`, whereas `\tilde{x}_0 = [0, 1]'` yields `\|\tilde{x}_1\|^2 = 4 > 1`:
  - `Papers.arxiv_2208_01414.exists_finiteTimeStable_not_stm_fullSpace` (`Papers/arxiv_2208_01414/StabilizationSTM.lean`)
  - `Papers.arxiv_2208_01414.exists_finiteTimeStabilizable_not_fullSpace_stm` (`Papers/arxiv_2208_01414/StabilizationSTM.lean`)
- **Formalized statement**: `Papers.arxiv_2208_01414.tfae_fullSpace_stm` characterizes full-space stability of the augmented system (`(a_aug) ↔ (b) ↔ ... ↔ (f)`), while projecting initial states by `E_1 = [I_n; 0]` (`Papers.arxiv_2208_01414.projE₁`) yields the exact LDMFS equivalences `Papers.arxiv_2208_01414.tfae_projected_stm` and `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_iff_proj_*` (`Papers/arxiv_2208_01414/StabilizationSTM.lean`).

---

### 3. Theorems 4.1–4.2 (Eqs. `(20)`–`(21)`, `ss.tex:743, 787–842`): Forward vs. Backward Lyapunov Operators and Horizon Indexing

- **Compiled source**: Section 4 (`ss.tex:743`) writes `\mathrm{eig}_{\max}(\bar{\varphi}_{k,0}' \bar{\varphi}_{k,0}) = \mathrm{eig}_{\max}(\mathrm{Tr}(\bar{\varphi}_{k,0} \bar{\varphi}_{k,0}'))` and formulates Theorem 4.1 (Eq. `(20)`) and Theorem 4.2 (Eq. `(21)`) as forward-propagating Lyapunov-type equations and inequalities on `2n × 2n` positive definite matrices `\{P_k\}_{k \in \mathcal{N}_T}` (`\bar{P}_0 = I_{2n}`, `P_0 \ge I_{2n}`, `P_k \le (\varepsilon_2/\varepsilon_1) I_{2n}`).
- **Discrepancies**:
  1. For a stacked matrix `X = [X_1; ...; X_r]`, `X' X` and `X X'` have the same nonzero spectrum, whereas `X' X = \sum_i X_i' X_i` and `\mathrm{Tr}(X X') = \sum_i X_i X_i'` are not Loewner-equivalent (`Matrix.exists_blockTrace_mul_transpose_self_loewner_gap` in `PaperLib/LinearAlgebra/Matrix/BlockTrace.lean`).
  2. Both directions `(⇒)` and `(⇐)` of Eqs. `(20)`–`(21)` fail for the LDMFS system (even with `n = 1`, `T = 1`, `R = I_1`, `ε₁ = ε₂ = 1`).
  3. In the proof of Theorem 4.2 (`ss.tex:833–842`), `H_{j+1} = M_j P_{j+1}^{-1}` does not preserve symmetry or positive definiteness, and when weights `R_k` vary with time, a single backward-inequality sequence `\{Q_k\}_{k \in \mathcal{N}_T}` remains sufficient (`isFiniteTimeStable_of_backwardLyapIneq`) but is not necessary (`(⇒)` fails), while requiring `P_j > 0` (`PosDef`) rather than `P_j \ge 0` (`PosSemidef`) also fails necessity at boundary trajectories.
- **Counterexamples**:
  - `Papers.arxiv_2208_01414.exists_fts_not_forwardLyap` and `Papers.arxiv_2208_01414.exists_forwardLyap_not_fts` (`Papers/arxiv_2208_01414/ForwardLyapunovErrata.lean`): refute both `(⇒)` and `(⇐)` of Eqs. `(20)`–`(21)` on `Plant 1 1 1 1` instances.
  - `Papers.arxiv_2208_01414.exists_fts_not_singleSeqBackwardLyapIneq` (`Papers/arxiv_2208_01414/BackwardLyapunov.lean`): on `n = 2`, `T = 2`, `ε₁ = ε₂ = 1`, `R = [I_2, \mathrm{diag}(1,3), \mathrm{diag}(12,1)]`, the plant `A_1 = \mathrm{diag}(1/2, 0)`, `C_1 = [[0,0],[1/2,0]]` is finite-time stable while no single backward sequence satisfies `R_k \le Q_k` and `backwardLyapOp Q_{k+1} \le Q_k`.
  - `Papers.arxiv_2208_01414.exists_fts_not_posDefBackwardLyap` (`Papers/arxiv_2208_01414/BackwardLyapunov.lean`): on the same `n = 2`, `T = 2` plant with `R = [I_2, 2 I_2, 8 I_2]`, finite-time stability holds while no positive definite `k = 2` backward chain exists.
- **Formalized statement**: `Papers.arxiv_2208_01414.backwardLyapOp` and `Papers.arxiv_2208_01414.backwardLyapIter` give exact necessary and sufficient conditions via `E₁`-projected, horizon-indexed positive semidefinite backward chains (`isLinearStochFiniteTimeStable_aug_iff_backwardLyapEq`, `isFiniteTimeStable_iff_backwardLyapEq`, `isFiniteTimeStable_iff_normBackwardLyapEq`, `isFiniteTimeStabilizable_iff_backwardLyapEq`, `isFiniteTimeStable_iff_backwardLyapIneqFamily`, `isFiniteTimeStabilizable_iff_backwardLyapIneqFamily` in `Papers/arxiv_2208_01414/BackwardLyapunov.lean`).

---

### 4. Theorem 4.3 (Eq. `(22)`, `ss.tex:846–911`) & Section 5 (Eq. `(24)`, `ss.tex:976–980`): Printed Seven-Block LMI

- **Compiled source**: Theorem 4.3 (Eq. `(22)`) states a seven-block LMI (`ss.tex:851–888`) involving `\Pi_1`–`\Pi_5` as a sufficient condition for non-fragile finite-time stabilization (quantifying unused matrices `\{Q_k\}_{k \in \mathcal{N}_{T-1}}`). In Section 5 (Eq. `(24)`, `ss.tex:976–980`), the numerical example omits the Bernoulli parameter `\bar{\alpha}`.
- **Discrepancies**:
  1. The printed LMI `(22)` inherits the forward-Lyapunov discrepancy of Eq. `(21)` and uses `-(ε₁/ε₂) I_{2n}` diagonal blocks instead of `-P_k^{-1}`, so its feasibility does not imply finite-time stability even when all uncertainty matrices vanish (`D = M = N_1 = N_2 = 0`).
  2. Block `\Pi_2` (`ss.tex:877–882`) contains only `B M` blocks and omits all `D M` perturbation terms (while `\Pi_3`–`\Pi_5` still couple `(C_1, C_2)` blocks to `N_1, N_2`), leaving `D \Delta K_{1,k}` and `D \Delta K_{2,k}` unconstrained.
- **Counterexamples**:
  - `Papers.arxiv_2208_01414.exists_printedLMI_not_fts_zero_uncertainty` (`Papers/arxiv_2208_01414/ForwardLyapunovErrata.lean`): `IsPrintedLMIFeasible` holds with `D = M = N_1 = N_2 = 0` while `IsFiniteTimeStabilizable` fails.
  - `Papers.arxiv_2208_01414.exists_printedLMI_not_fts_omitted_D` (`Papers/arxiv_2208_01414/ForwardLyapunovErrata.lean`): `IsPrintedLMIFeasible` holds with `B = 0` and `D = 10^5`, `M = N_1 = 1/100` while `IsFiniteTimeStabilizable` fails (`E[x_1^2] \ge 25 > 2`).
- **Amended formulation & Section 5 verification**: `Papers.arxiv_2208_01414.repairedLMI`, `isFiniteTimeStable_of_repairedLMI`, `isFiniteTimeStabilizable_of_repairedLMI`, their strict `(-·).PosDef` forms, and the affine convex synthesis criterion `synthLMI` / `isFiniteTimeStabilizable_of_synthLMI` (`Papers/arxiv_2208_01414/LyapunovLMI.lean`) incorporate both `B M` and `D M` uncertainty blocks into a sound sufficient LMI. For the Section 5 stock-market plant, `Papers.arxiv_2208_01414.stockMarket_finiteTimeStabilizable` (`Papers/arxiv_2208_01414/Section5Witnesses.lean`) verifies finite-time stabilizability uniformly for every `\bar{\alpha} \in [0, 1]`.

## Source & Attribution

- **Title**: *Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems*
- **Author(s)**: Tianliang Zhang, Feiqi Deng, Peng Shi
- **Copyright**: Copyright © 2022 Tianliang Zhang, Feiqi Deng, Peng Shi (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2208.01414> (`arXiv:2208.01414v3`); arXiv `math.OC` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. The formalization models the LDMFS plant, norm-bounded controller-gain uncertainties `ΔK₁,k = M F_k N₁`, `ΔK₂,k = M F_k N₂` (`F_kᵀ F_k ≤ I`), and mutually independent white-noise/Bernoulli processes `(w_k, α_k)` directly on Mathlib's `MeasureTheory`, `ProbabilityTheory.iIndepFun`, `Matrix`, `MatrixOrder`, `Matrix.PosDef`, and `CFC.sqrt`, reusing block-trace Kronecker identities (`PaperLib.LinearAlgebra.Matrix.BlockTrace`) and Petersen's uncertainty LMI (`PaperLib.Optimization.Conic.PetersenLMI`).

Where statements in `arXiv:2208.01414v3` require side conditions or structural repairs (detailed with compiling counterexamples and amended theorems in `## Formalization Notes`), both the verbatim statements/disproofs and the amended theorems are formalized. Specifically:

- **Section 2 (Eq. (2), Definition 2.1, Lemma 2.1)**: Plant/controller data, `IsAdmissibleUncertainty`, `BernoulliWhiteNoise` with concrete `productNoise` realization on `ProductNoiseOmega`, finite-time stability/stabilizability (`IsFiniteTimeStable`, `IsFiniteTimeStabilizable`), and Kronecker mixed-product identity.
- **Section 3 (Lemmas 3.1–3.5, Theorem 3.1)**: Mean/centered state decoupling (`augState`), forward and backward block STMs (`psiBlock`, `phiVarBlock`, `phiBlock`, `psiSTM`, `phiVarSTM`, `phiSTM`), mean-square state-transition identities, normalized system reduction, full-space STM equivalence (`tfae_fullSpace_stm`), `E₁`-projected exact equivalences (`tfae_projected_stm`), and counterexamples to full-space necessity and frozen-subscript normalization.
- **Section 4 (Lemma 4.1, Theorems 4.1–4.3)**: Block-trace transpose and Kronecker sandwiching identities, forward block-trace propagation under `forwardLyapOp`, counterexamples to the verbatim forward Lyapunov equations/inequalities and printed seven-block LMI (`ForwardLyapunovErrata`), repaired backward Lyapunov equations and horizon-indexed inequalities (`BackwardLyapunov`) with necessity sharpness counterexamples, and repaired non-fragile Petersen LMI `repairedLMI` together with its affine convex synthesis formulation `synthLMI` (`LyapunovLMI`).
- **Section 5 (Eq. (24))**: Complete verification of the stock-market price control example (`ε₁ = 10`, `ε₂ = 20`, `T = 20`, `R_k = e^{-k/10}`, `γ = 0.5086`, `K₁ = 0.9627`, `K₂ = 0.7737`) uniformly across all `ᾱ ∈ [0, 1]`, open-loop instability at `x₀ = 3`, plus a 2D non-diagonal time-varying `R_k` stabilizability witness and the Lemma 3.3 subscript-mismatch witness (`Section5Witnesses`).

## Module Map

| Module | Source correspondence | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_01414/Defs.lean` | Sec. 2 (Eqs. (2)–(3)) | `Plant`, `Controller`, `IsAdmissibleUncertainty`, `BernoulliWhiteNoise`, `ProductNoiseOmega`, `productNoise`, `pastSigma` |
| `Papers/arxiv_2208_01414/System.lean` | Sec. 2 & Sec. 3 preamble | `state`, `meanState`, `centeredState`, `augState`, `augA₁`/`augA₂`/`augC₁`/`augC₂`, decoupling |
| `Papers/arxiv_2208_01414/StabilityDefs.lean` | Sec. 2 (Definition 2.1) & Sec. 3 | `augLinearState`, `IsFiniteTimeStable`, `IsFiniteTimeStabilizable`, 2D witness `samplePlant` |
| `Papers/arxiv_2208_01414/StateTransition.lean` | Lemmas 2.1, 3.1, 3.2 | `kronecker_mixed_product`, `psiBlock`/`phiVarBlock`/`phiBlock`, mean-square identities |
| `Papers/arxiv_2208_01414/NormalizedSTM.lean` | Lemmas 3.3, 3.4, 3.5 | `Rbar`, `sqrtRbar`, `invSqrtRbar`, `normA₁`/`normA₂`/`normC₁`/`normC₂`, `psiBarBlock`/`phiBarBlock` |
| `Papers/arxiv_2208_01414/StabilizationSTM.lean` | Theorem 3.1 | `projE₁`, `tfae_fullSpace_stm`, `tfae_projected_stm`, full-space `(a) ⇒ (b)` counterexamples |
| `Papers/arxiv_2208_01414/ForwardLyapunovErrata.lean` | Sec. 4 verbatim equations & LMI | `forwardLyapOp`, `printedLMI`, and counterexamples to verbatim Eqs. (20)–(22) |
| `Papers/arxiv_2208_01414/BackwardLyapunov.lean` | Lemma 4.1, Theorems 4.1–4.2 | `backwardLyapOp`, `backwardLyapIter`, amended Theorems 4.1–4.2, sharpness counterexamples |
| `Papers/arxiv_2208_01414/LyapunovLMI.lean` | Theorem 4.3 | `repairedLMI` (`≤ 0` and strict `PosDef`), affine convex synthesis `synthLMI` |
| `Papers/arxiv_2208_01414/Section5Witnesses.lean` | Sec. 5 (Eq. (24)), Lemma 3.3 | Stock-market validation (`T = 20`), 2D non-diagonal witness, Lemma 3.3 subscript witness |
| `Papers/arxiv_2208_01414.lean` | Umbrella export | Re-exports all 10 formalization modules in `Papers.arxiv_2208_01414` |

Shared mathematical infrastructure imported from `PaperLib`:
- `PaperLib.LinearAlgebra.Matrix.BlockTrace`: `Matrix.blockTrace`, Kronecker block-sandwiching (`Matrix.blockTrace_reindex_one_kronecker_of_mul_mul_transpose`), Gram–Cogram Loewner duality, and non-commutativity / block-trace Loewner-gap witnesses.
- `PaperLib.Optimization.Conic.PetersenLMI`: strict negative-definite Loewner calculus, nested 3-block Schur complement (`Matrix.petersenBlockLMI`), and Petersen's quadratic uncertainty lemma.
