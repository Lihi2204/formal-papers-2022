# Concentration of Data Encoding in Parameterized Quantum Circuits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, propositions, and
corollaries from Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and Xin Wang, *"Concentration of Data
Encoding in Parameterized Quantum Circuits"* (`arXiv:2206.08273v1`). All formalized theorems,
repairs, and counterexamples are proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

All entries below concern compiled mathematical statements in Guangxi Li, Ruilin Ye, Xuanqiang
Zhao, and Xin Wang, *"Concentration of Data Encoding in Parameterized Quantum Circuits"*,
`arXiv:2206.08273v1` (`arXiv_v1.tex`, excluding commented text and
the `\iffalse ... \fi` draft block at lines 1203–1417). Each entry documents the exact discrepancy,
a compiling Lean counterexample satisfying all standing and local assumptions of the paper, and the
repaired Lean theorem(s) proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Lemma S3 (`arXiv_v1.tex` Appendix B, lines 923–925, 956–958)

- **Source statement**: Given a Hermitian matrix $H \in \mathbb{C}^{n \times n}$ whose eigenvalues
  are all at most $\lambda$, and an arbitrary matrix $Q \in \mathbb{C}^{n \times n}$ whose singular
  values are all at most $s$, the largest eigenvalue of $Q H Q^\dagger$ is at most $s^2 \lambda$.
- **Note**: In line 958 of the proof, the bound
  $\bm{x}^\dagger Q H Q^\dagger \bm{x} \le \|\tilde{\bm{x}}\|_2^2 \lambda \le s^2 \lambda$
  uses $\|\tilde{\bm{x}}\|_2^2 \le s^2$, which requires $0 \le \lambda$. When $\lambda < 0$,
  multiplying $\|\tilde{\bm{x}}\|_2^2 \le s^2$ by $\lambda$ reverses the inequality. (Later in the
  proof of Theorem 2, Lemma S3 is only invoked with $\lambda = \mathrm{e}^{-\sigma^2} \ge 0$.)
- **Compiling Lean counterexample**:
  `Papers.arxiv_2206_08273.lem_xQHQx_counterexample` in
  `Papers/arxiv_2206_08273/SpectralBounds.lean` ($H = -I_2$, $\lambda = -1$, $Q = 0$, $s = 1$,
  giving $\lambda_{\max}(Q H Q^\dagger) = 0 > -1 = s^2 \lambda$).
- **Amended Lean theorems**:
  `Papers.arxiv_2206_08273.isHermitian_conj_eigenvalues_le_of_singularValues_le` and
  `Papers.arxiv_2206_08273.isHermitian_conj_maxEigenvalue_le_of_singularValues_le` in
  `Papers/arxiv_2206_08273/SpectralBounds.lean`, which include the explicit hypothesis `0 ≤ lam`.

---

### 2. Generalization (II) (`arXiv_v1.tex` Appendix B, line 1088)

- **Source statement**: For an encoding circuit whose parameterized layers contain only $R_y$
  rotation gates alternating with arbitrary groups $\mathrm{Etg}_i$ of two-qubit `CNOT` or `CZ`
  entangling gates (Fig. 3 / Fig. S2), the largest singular value of
  $\mathcal{T}_{d-1} \mathcal{E}_{d-1} \mathcal{T}_d$ is claimed to be at most
  $\mathrm{e}^{-\sigma^2 / 2}$, yielding the concentration bound
  $D_2(\bar{\rho} \| \mathbbm{1}) \le \log_2(1 + (2^n - 1)\mathrm{e}^{-\lfloor D/2 \rfloor \sigma^2})$.
- **Note**: For $n \ge 3$ qubits, an individual two-qubit `CNOT` or `CZ` layer
  can act trivially on qubits supporting a nonzero $Y$-type Pauli string $\alpha \in \{I, Y\}^n$
  (which is fixed by the $R_y$ expectation transition matrices $\mathcal{T}_d$), thereby mapping
  a nonzero $\{I, Y\}^n$ string into itself (for instance,
  $\mathrm{CNOT}_{0,1}(I \otimes I \otimes Y \otimes I) = I \otimes I \otimes Y \otimes I$,
  and $\mathrm{CNOT}_{2,3}(Y \otimes Y \otimes I \otimes I) = Y \otimes Y \otimes I \otimes I$,
  whereas on the acted-upon pair a two-qubit `CNOT` maps every nonzero $\{I, Y\}^2$ string out
  of $\{I, Y\}^2$, e.g. $\mathrm{CNOT}(Y \otimes Y) = -X \otimes Z$).
  Consequently, $\mathcal{T}_{d-1} \mathcal{E}_{d-1} \mathcal{T}_d$ can retain singular value $1$,
  and the $\lfloor D / 2 \rfloor$ divergence bound fails without a $Y$-mixing condition on the
  entangling layers.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2206_08273.singVal_ryTwoLayer_counterexample` in
    `Papers/arxiv_2206_08273/RyEtgCounterexample.lean` ($n = 4$ qubits with a single
    `embedTwoQubit 0 1 _ cnotGate` layer: $\mathcal{T}_1 \mathcal{E} \mathcal{T}_2$ has a
    singular value $> \mathrm{e}^{-\sigma_0^2 / 2}$ for every $\sigma_0 > 0$).
  - `Papers.arxiv_2206_08273.gen_ii_ryEtg_counterexample` in
    `Papers/arxiv_2206_08273/RyEtgCounterexample.lean` ($n = 4$, $D = 10$, $\sigma_0 = 1$,
    $\mu_{0,0} = \pi / 2$ and $0$ elsewhere, $\mathrm{Etg}_0 = \mathrm{CNOT}_{0,1}$, and
    $\mathrm{Etg}_i = \mathrm{CNOT}_{2,3}$ for $i \ge 1$, giving
    $\log_2(1 + 15\,\mathrm{e}^{-5}) < D_2(\bar{\rho} \| \mathbbm{1})$).
- **Amended Lean theorems**:
  `Papers.arxiv_2206_08273.posSemidef_ry_twoLayer_contraction`,
  `Papers.arxiv_2206_08273.petzRenyiD2_expectedRyEtgState_le`, and
  `Papers.arxiv_2206_08273.petzRenyiD2_integral_ryEtgEncodedState_le` in
  `Papers/arxiv_2206_08273/GeneralCircuit.lean` (assuming `IsYMixingUnitary (Etg i)` for all
  entangling layers), together with explicit realizations on two-qubit `CNOT`/`CZ` gates
  (`isYMixingUnitary_cnotGate`, `isYMixingUnitary_czGate` in
  `Papers/arxiv_2206_08273/GeneralCircuit.lean`) and on $2k$-qubit parallel `CNOT`/`CZ` layers
  (`isYMixingUnitary_pairedLayer_cnotGate`, `isYMixingUnitary_pairedLayer_czGate`,
  `petzRenyiD2_integral_ryEtg_pairedCnot_le` in
  `Papers/arxiv_2206_08273/RyEtgCounterexample.lean`).

---

### 3. Proposition 4 (`arXiv_v1.tex` Section 3.1, lines 359–366; Appendix D, lines 1149–1196)

- **Source statement**: Under Definition 3 and depth
  $D \ge \frac{1}{\sigma^2}((n+4)\ln 2 + 2\ln(1/\epsilon))$ with $\epsilon \in (0, 1)$, the
  partial derivative of the softmax cross-entropy loss satisfies
  $|\partial L(\bm{\theta}; \mathcal{D}) / \partial \theta_i| \le K \epsilon$ with probability at
  least $1 - 2\mathrm{e}^{-M\epsilon^2 / 8}$.
- **Note**: In Appendix D Eq. (S76) (line 1185), the proof notes
  $|\partial L^{(m)} / \partial h_l| \le 1$ and replaces
  $\sum_{m=1}^{KM} \sum_{l=1}^K \frac{\partial L^{(m)}}{\partial h_l} \frac{\partial h_l}{\partial \theta_i}$
  inside the absolute value by $\sum_{m=1}^{KM} \sum_{l=1}^K \frac{\partial h_l}{\partial \theta_i}$,
  omitting the sample-dependent multiplier $\partial L^{(m)} / \partial h_l$. Because
  $\partial L^{(m)} / \partial h_l = \mathrm{softmax}(h(\bm{x}^{(m)}))_l - y_l^{(m)}$ is
  correlated with $\partial h_l / \partial \theta_i = \mathrm{Tr}(\tilde{H}_l \rho(\bm{x}^{(m)}))$,
  their product can have nonzero expectation even when $\mathbb{E}[\partial h_l / \partial \theta_i] = 0$.
  In addition, Eqs. (S79)–(S80) (lines 1188–1192) apply Corollary 1 simultaneously to all $K^2$
  class-observable pairs $(k, l)$ without a $K^2$ union-bound factor in the failure probability.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2206_08273.prop_bound_gradient_counterexample` in
  `Papers/arxiv_2206_08273/ClassificationLoss.lean` ($n = 1$, $D = 1$, $K = 2$, $M = 10^6$,
  $\sigma_0 = 10$, $\epsilon = 1/100$, $H = (Z, X)$, $U(\theta) = R_y(\theta)$ at $\theta = 0$,
  where $\mathbb{P}(|\partial L / \partial \theta| \le K \epsilon) \le 2\mathrm{e}^{-25} <
  1 - 2\mathrm{e}^{-M\epsilon^2 / 8}$).
- **Amended Lean theorems**:
  `Papers.arxiv_2206_08273.fixedWeight_gradient_concentration` (for sample-independent weights
  $w_{k,l}$ with $|w_{k,l}| \le 1$) and
  `Papers.arxiv_2206_08273.classAveraged_softmax_gradient_concentration` (for the softmax
  cross-entropy loss evaluated on class-averaged empirical states $\bar{\rho}_{k,M}$), each proved
  with the sharp union-bound probability $1 - 2 K^2 \mathrm{e}^{-M\epsilon^2 / 8}$ in
  `Papers/arxiv_2206_08273/ClassificationLoss.lean`.

---

### 4. Proposition 5 (`arXiv_v1.tex` Section 3.2, lines 396–401)

- **Source statement**: Under Definition 3 and depth
  $D \ge \frac{1}{\sigma^2}((n+4)\ln 2 + 2\ln(1/\epsilon))$ with $\epsilon \in (0, 1)$, the
  empirical optimal POVM success probability
  $p_{\mathrm{succ}} = \max_{\{\Pi_k\}} \frac{1}{K} \sum_{k=1}^K \mathrm{Tr}(\Pi_k \bar{\rho}_{k,M})$
  (Eq. (12), lines 389–392) is claimed to satisfy $p_{\mathrm{succ}} \le 1/K + \epsilon$ with
  probability at least $1 - 2\mathrm{e}^{-M\epsilon^2 / 8}$.
- **Note**: Corollary 1 controls $|\mathrm{Tr}(H(\bar{\rho}_{k,M} - \mathbbm{1}))|$
  only for a fixed observable $H$ chosen independently of the samples $\{\bm{x}^{(m)}\}$. In Eq. (12),
  however, the POVM $\{\Pi_k\}$ is maximized *after* drawing the $KM$ pure encoded states. Whenever
  $M \ll 2^n$, each empirical class state $\bar{\rho}_{k,M}$ has rank at most $M$, so a
  sample-dependent POVM projecting onto the support of $\bar{\rho}_{0,M}$ achieves success
  probability close to $1$ with high probability.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2206_08273.prop_quantum_state_discrimination_counterexample` (using CNOT
  entangling layers `embedTwoQubit 0 1 _ cnotGate`) and
  `Papers.arxiv_2206_08273.prop_quantum_state_discrimination_counterexample_of_unitary`
  (for arbitrary unitary entanglers) in `Papers/arxiv_2206_08273/StateDiscrimination.lean`
  ($n = 14$, $D = 25$, $K = 2$, $M = 1000$, $\sigma_0 = 1$, $\epsilon = 1 / 4$, showing
  $\mathbb{P}(p_{\mathrm{succ}} \le 1 / K + \epsilon) < 1 - 2\mathrm{e}^{-M\epsilon^2 / 8}$).
- **Amended Lean theorems**:
  - `Papers.arxiv_2206_08273.expected_optimalPovmSuccessProb_le`: unrestricted supremum over all
    POVMs for the population-average states $\bar{\rho}_k$, bounded by $1/K + \epsilon/2$.
  - `Papers.arxiv_2206_08273.fixedPOVM_discrimination_concentration_sharp` and
    `Papers.arxiv_2206_08273.fixedPOVM_discrimination_concentration`: empirical concentration
    bounds $\le 1/K + \epsilon$ for any fixed sample-independent POVM, with probabilities at least
    $1 - \mathrm{e}^{-KM\epsilon^2 / 2}$ and $1 - 2\mathrm{e}^{-M\epsilon^2 / 8}$, respectively.

## Source & Attribution

- **Title**: *Concentration of Data Encoding in Parameterized Quantum Circuits*
- **Author(s)**: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, Xin Wang
- **Copyright**: Copyright © 2022 Guangxi Li, Ruilin Ye, Xuanqiang Zhao, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08273 (`arXiv:2206.08273v1`); Advances in Neural Information Processing Systems (NeurIPS), 2022,   35: 19456-19469
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Compiled source**: `arXiv_v1.tex` (up to `\end{document}`,
  excluding commented-out text and the `\iffalse ... \fi` block at lines 1203–1417).
- **Axioms**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), reusing canonical carriers from Mathlib, TauCeti, and PaperLib
  (`Matrix.IsDensityMatrix`, `Matrix.piKronecker`, `Matrix.traceNorm`,
  `Matrix.IsHermitian.maxEigenvalue`, `LinearMap.singularValues`, `TauCeti.pauli`,
  `Finset.logSumExp`/`Finset.softmax`, `ProbabilityTheory.HasSubgaussianMGF`).
- **Theoretical coverage and verified formalization notes**: Every formalizable mathematical definition,
  lemma, theorem, proposition, and corollary in `arXiv:2206.08273v1` (up to `\end{document}`,
  excluding the uncompiled `\iffalse ... \fi` block) is formalized inside
  `namespace Papers.arxiv_2206_08273` (the informal $U1$ single-rotation remark in Section 2.2
  is concretized via `IsYMixingUnitary` in Generalization (II)). Four statements in the source
  require side conditions or modifications (`## Formalization Notes`), for which compiling Lean counterexamples
  and amended theorems are included:
  1. **Lemma S3**: counterexample (`lem_xQHQx_counterexample`) and repaired
     nonnegative-$\lambda$ bound (`isHermitian_conj_maxEigenvalue_le_of_singularValues_le`).
  2. **Appendix B Generalization (II)**: singular-value and divergence counterexamples on CNOT
     layers (`singVal_ryTwoLayer_counterexample`, `gen_ii_ryEtg_counterexample`) together with the
     repaired `IsYMixingUnitary` bound (`petzRenyiD2_integral_ryEtgEncodedState_le`) and explicit
     $2k$-qubit parallel `CNOT`/`CZ` instantiations (`isYMixingUnitary_pairedLayer_cnotGate`,
     `isYMixingUnitary_pairedLayer_czGate`, `petzRenyiD2_integral_ryEtg_pairedCnot_le`).
  3. **Proposition 4**: 1-qubit counterexample
     (`prop_bound_gradient_counterexample`) and repaired $1 - 2K^2\mathrm{e}^{-M\epsilon^2/8}$
     bounds (`fixedWeight_gradient_concentration`, `classAveraged_softmax_gradient_concentration`).
  4. **Proposition 5**: post-sampling CNOT counterexample
     (`prop_quantum_state_discrimination_counterexample`) together with the population-average
     unrestricted POVM bound (`expected_optimalPovmSuccessProb_le`) and fixed-POVM concentration
     bounds (`fixedPOVM_discrimination_concentration_sharp`,
     `fixedPOVM_discrimination_concentration`).
- **Experimental sections**: Section 4 reports numerical Paddle Quantum simulations on synthetic
  and MNIST datasets; those experimental runs are not re-executed.

## Section-to-Module Map

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1.1 (Eq. (1)), Sec. 2.1 (Eq. (4)), App. B (Eqs. (S15), (S40), (S42)) | Pauli basis, $R_x/R_y/R_z$, $U3$, `zeroState`, `maxMixedState`, Parseval, Petz–Rényi $D_2$ and $D_\alpha$ | [`Defs.lean`](Papers/arxiv_2206_08273/Defs.lean) |
| Section 2.1, Appendix A (Lemma S1, Eq. (S6), Eqs. (S2)–(S10)), Appendix B | $\mathbb{E}[\cos X], \mathbb{E}[\sin X]$, Gaussian sum stability, matrix Bochner integrability, independence factorization | [`GaussianTrig.lean`](Papers/arxiv_2206_08273/GaussianTrig.lean) |
| Appendix B, Table 1 & Eqs. (S19)–(S41) | `cnotGate`/`czGate` Pauli conjugation (32 entries), `embedTwoQubit`, `pauliTransition`, `tracelessSubmatrix` | [`PauliTransition.lean`](Papers/arxiv_2206_08273/PauliTransition.lean) |
| Section 2.1 (Theorem 1, Eqs. (2)–(5)) & Appendix A (Eqs. (S1)–(S13)) | Warm-up $R_y$-only circuit concentration, tightness, asymptotic approximations | [`WarmupRy.lean`](Papers/arxiv_2206_08273/WarmupRy.lean) |
| Appendix B (Lemmas S2–S3, Eqs. (S57)–(S58)) & Appendix C (Eqs. (S66)–(S70)) | Spectral bounds, Lemma S3 disproof/repair, Kronecker Loewner contraction, fidelity, Fuchs–van de Graaf, $-\log_2 F \le D_2$ | [`SpectralBounds.lean`](Papers/arxiv_2206_08273/SpectralBounds.lean) |
| Section 2.2 (Theorem 2, Eq. (6), Fig. 3) & Appendix B (Fig. S2, Eqs. (S40)–(S61), Gen. (II)) | General $U3$-Etg bound and $Y$-mixing $R_y$-Etg bound (repaired Generalization (II)) | [`GeneralCircuit.lean`](Papers/arxiv_2206_08273/GeneralCircuit.lean) |
| Section 2.2 (Eq. (7), $U2$ remark) & Appendix B Generalization (I) | Exact two-sided Eq. (7) bounds, `rotXTransition`, and all six two-distinct-Pauli-axis rotation pairs | [`Generalizations.lean`](Papers/arxiv_2206_08273/Generalizations.lean) |
| Appendix B, Generalization (II) | Even-qubit $2k$ `pairedLayer` `IsYMixingUnitary` proofs and CNOT counterexamples | [`RyEtgCounterexample.lean`](Papers/arxiv_2206_08273/RyEtgCounterexample.lean) |
| Section 2.2 (Corollary 1, Eq. (8)) & Appendix C (Eqs. (S62)–(S70)) | Empirical Hoeffding concentration bound `coro_probability` | [`SampleConcentration.lean`](Papers/arxiv_2206_08273/SampleConcentration.lean) |
| Section 3.1 (Definition 3, Eqs. (9)–(11), Proposition 4) & Appendix D (Eqs. (S71)–(S80)) | Cross-entropy softmax loss, parameter-shift rule, Proposition 4 disproof & repairs | [`ClassificationLoss.lean`](Papers/arxiv_2206_08273/ClassificationLoss.lean) |
| Section 3.2 (Eqs. (12)–(13), Proposition 5) | POVM discrimination, Proposition 5 disproof & repaired population/fixed-POVM bounds | [`StateDiscrimination.lean`](Papers/arxiv_2206_08273/StateDiscrimination.lean) |
| Root export module | Re-exports all 11 formalization modules under `Papers.arxiv_2206_08273` | [`../arxiv_2206_08273.lean`](Papers/arxiv_2206_08273/) |
