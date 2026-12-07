# Graph-Combinatorial Approach for Large Deviations of Markov Chains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giorgio Carugno, Pierpaolo Vivo, and Francesco Coghi, *Graph-combinatorial
approach for large deviations of Markov chains* (`arXiv:2201.00582v2`, `Main_Combinatorial.tex`,
*J. Phys. A: Math. Theor.* 55 295001 (2022)).

## Source & Attribution

- **Title**: *Graph-combinatorial approach for large deviations of Markov chains*
- **Author(s)**: Giorgio Carugno, Pierpaolo Vivo, Francesco Coghi
- **Copyright**: Copyright © 2022 Giorgio Carugno, Pierpaolo Vivo, Francesco Coghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00582 (`arXiv:2201.00582v2`); DOI: https://doi.org/10.1088/1751-8121/ac79e6; J. Phys. A: Math. Theor. 55 295001 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are `sorry`-free and verified inside `namespace Papers.arxiv_2201_00582`
under standard Lean axioms, with zero custom axioms or external megatheorems. All mathematical
definitions, finite-time combinatorial expansions, BEST / Matrix-Tree walk enumerations,
Radon–Nikodym tilting boundary estimates, Stirling/Laplacian asymptotics, saddle-point /
Perron–Frobenius / Doob-transform characterizations, Markov kernel / Kullback–Leibler /
contraction bridges, Legendre–Fenchel duality, and two-state spectral, combinatorial, complex
contour/residue, minimizer, and `s → ±∞` asymptotic theorems in `arXiv:2201.00582v2`
(`Main_Combinatorial.tex`) are formalized.

* **Informal heuristic continuum steps and plots**: Heuristic steps replacing discrete sums by
  continuous integrals (`eq:SumtoInt`, `eq:largenmgf`) and numerical figures (Figs. 2–4) are not
  formalized literally as plots/unjustified approximations; instead, their rigorous mathematical
  content is proved via Stirling limits (`tendsto_inv_mul_log_comb_factor_eq_actionGraphEntropy`),
  Laplacian minor scaling (`det_submatrix_inLaplacianMatrix_smul`), Radon–Nikodym boundary vanishing
  (`radon_nikodym_boundary_error_tendsto`), Perron–Frobenius SCGF limits
  (`tendsto_inv_mul_log_trajMGF_eq_log_perronRoot`), saddle-point existence and criticality
  (`isSaddlePoint_iff_deriv_zero`, `exists_isSaddlePoint_of_pos`), Legendre–Fenchel duality
  (`legendreFenchel_sup_eq_rateFunctional`), and the exact two-state parameter and `s → ±∞` theorems
  in [`TwoStateLargeDeviations.lean`](Papers/arxiv_2201_00582/TwoStateLargeDeviations.lean).
* **Source version**: Formalized against `arXiv:2201.00582v2`, the latest non-withdrawn version
  present in `arXiv:2201.00582`.

## Formalization Notes

Eight typographical, sign, or missing-condition discrepancies in `arXiv:2201.00582v2`
(`Main_Combinatorial.tex`) were identified and resolved with machine-checked counterexamples on
genuine Markov-chain trajectories and stochastic matrices (under standard Lean axioms in
[`ErrataWitnesses.lean`](Papers/arxiv_2201_00582/ErrataWitnesses.lean)) together with the repaired statements and all
downstream proofs. None of these discrepancies affect the paper's overall mathematical program once
repaired.

### 1. Sign of the i.i.d. rate functional in `eq:FinProofMarkov5` (`Main_Combinatorial.tex:194, 196`, `arXiv:2201.00582v2`)

* **Printed statement**: Lines 194 and 196 write
  $$-\lim_{n\to\infty} \frac{1}{n}\ln \mathbb{P}(L_n^{(2)} = \nu) = \sum_{i,j=1}^N \nu_{ij} \ln \frac{\zeta_j}{\Pi_{ij}} + \lim_{n\to\infty}\frac{1}{n}\ln(\dots) = \sum_{i,j=1}^N \nu_{ij}\left(\ln\frac{\zeta_j}{\Pi_{ij}} - \ln\left(\frac{\nu_{ij}}{\mu_i \zeta_j}\right)\right).$$
* **Discrepancy and repair**: Pulling a minus sign across the product inside $-\frac{1}{n}\ln \mathbb{P}(L_n^{(2)} = \nu)$ requires subtracting the i.i.d. boundary limit $-\lim_{n\to\infty}\frac{1}{n}\ln(\dots)$, which adds $+ H_{\mathrm{i.i.d.}}[\nu] = +\sum_{i,j}\nu_{ij}\ln(\nu_{ij}/(\mu_i \zeta_j))$ rather than subtracting it. With the printed minus sign, the right-hand side evaluates to $H[\nu] - 2 H_{\mathrm{i.i.d.}}[\nu]$ instead of $H[\nu]$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_iid_tilting_sign_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) constructs the uniform 2-state chain $P_{ij} = \tfrac{1}{2}$, i.i.d. reference $\zeta_j = \tfrac{1}{2}$, and balanced pair measure $\nu = \bigl(\begin{smallmatrix} 3/8 & 1/8 \\ 1/8 & 3/8 \end{smallmatrix}\bigr)$, proving $\mathrm{printedRHS} = -H[\nu] < 0 < H[\nu] = \mathrm{repairedRHS}$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.rateFunctional_eq_tilted_add_iid` in [`Defs.lean`](Papers/arxiv_2201_00582/Defs.lean) and `Papers.arxiv_2201_00582.radon_nikodym_pairEmpirical_ratio_bounds` in [`LargeDeviationDuality.lean`](Papers/arxiv_2201_00582/LargeDeviationDuality.lean).

### 2. Swapped `+1` offsets in the endpoint Kirchhoff Kronecker deltas (`Main_Combinatorial.tex:260, 328`, `arXiv:2201.00582v2`)

* **Printed statement**: Line 260 (and line 328 of `eq:permutationperformed`) encodes open paths from node $1$ to $F \neq 1$ via
  $$\delta_{\sum_j t_{1j} + 1,\, \sum_j t_{j1}} \, \delta_{\sum_j t_{Fj},\, \sum_j t_{jF} + 1}.$$
* **Discrepancy and repair**: As stated in the preceding prose (`Main_Combinatorial.tex:257`) and in the large-$n$ limit (`Main_Combinatorial.tex:351`), an open walk from $1$ to $F \neq 1$ has one extra outgoing jump at $1$ and one extra incoming jump at $F$:
  $$\sum_j t_{1j} = 1 + \sum_j t_{j1}, \qquad 1 + \sum_j t_{Fj} = \sum_j t_{jF}.$$
* **Witness**: [`Papers.arxiv_2201_00582.errata_kirchhoff_path_sign_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) verifies on the single-step trajectory $X = (0, 1)$ that the prose relations hold while the swapped Kronecker-delta identities at line 260 fail.
* **Repaired formalization**: `Papers.arxiv_2201_00582.jumpCount_cycle_or_path` in [`Defs.lean`](Papers/arxiv_2201_00582/Defs.lean) and `Papers.arxiv_2201_00582.trajMGF_dirac_eq_combinatorial` in [`CombinatorialMGF.lean`](Papers/arxiv_2201_00582/CombinatorialMGF.lean).

### 3. Omitted factorial on $\sum_j t_{j1}$, $\Omega_1(\mathbf{M}_T)$ vs. $\Omega(\tilde{\mathbf{M}}_T)$, and unguarded $(\sum_j t_{ji} - 1)!$ (`Main_Combinatorial.tex:299, 303, 306, 310, 322, 327`, `arXiv:2201.00582v2`)

* **Printed statement**: Lines 299, 303, and 310 write
  $$\Omega(\cdot) \prod_{i \neq 1}^N \left(\sum_{j=1}^N t_{ji} - 1\right)! \left(\sum_{j=1}^N t_{j1}\right),$$
  with line 303 writing $\Omega_1(\mathbf{M}_T)$ and line 306 stating $\Omega(\tilde{\mathbf{M}}_T) = \det(L_1) = \Omega_1(\mathbf{M}_T)$, while `eq:ThetaFin` (line 322) and `eq:permutationperformed` (line 327) write
  $$\det(L_1) \prod_{i=1}^N \frac{\left(\sum_{j=1}^N t_{ji} - 1\right)!}{\prod_{j=1}^N t_{ij}!} \sum_{k=1}^N t_{k1}.$$
* **Discrepancy and repair**:
  1. In lines 299, 303, and 310, isolating $i = 1$ from the BEST product omits the factorial on the node-$1$ factor: $(\sum_j t_{j1} - 1)! \cdot (\sum_j t_{j1}) = (\sum_j t_{j1})!$.
  2. In lines 303 and 306, $\Omega(\tilde{\mathbf{M}}_T) = \det(L_1)$ holds on the closed multigraph $\tilde{\mathbf{M}}_T$ (`card_inArborescence_closingMultigraph`), whereas $\Omega_1(\mathbf{M}_T)$ on the unclosed multigraph $\mathbf{M}_T$ can be strictly smaller (and vanishes whenever $F$ cannot reach $1$ in $\mathbf{M}_T$, as the $1$-rooted in-arborescences of $\tilde{\mathbf{M}}_T$ may traverse the closing edge $F \to 1$).
  3. In `eq:ThetaFin` and `eq:permutationperformed`, writing $(\sum_j t_{ji} - 1)! \cdot \sum_k t_{k1}$ over all $i \in \{1, \dots, N\}$ produces $(-1)! \cdot 0$ whenever $\sum_j t_{j1} = 0$ (which occurs even on connected open paths such as $0 \to 1$, where $T' = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ has $\det(L_0) = 1$ and in-degree $0$ at node $0$) and produces $(-1)!$ at any unvisited vertex $i$ with $\sum_j t_{ji} = 0$. The uniform exact formula evaluates the deleted Laplacian minor and BEST factorial product on the active vertex set $S = \{u \in V : \sum_j t_{uj} + \sum_j t_{ju} > 0\}$ with $(\sum_{j \in S} t_{j,v_0})! \prod_{i \in S \setminus \{v_0\}} (\sum_{j \in S} t_{ji} - 1)!$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_theta_missing_factorial_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) verifies all three discrepancies: for $T = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ ($n = 4$ cycles from $0$), line 310 gives $3 \neq 6 = \mathrm{cycleWalkCount}\, 0\, 4\, T \cdot \prod_{i,j} T_{ij}!$; for $T' = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, `detL₀ T' = 1` and `closingMultigraph T' 1 0` admits the `0`-rooted in-arborescence `{none}`, whereas `countMultigraph T'` has zero `0`-rooted in-arborescences ($\Omega_0(\mathbf{M}_{T'}) = 0$), $\sum_k T'_{k0} = 0$, and `pathWalkCount 0 1 1 T' = 1 = combTheta 0 T'`.
* **Repaired formalization**: `Papers.arxiv_2201_00582.card_inArborescence_closingMultigraph` in [`CombinatorialWalks.lean`](Papers/arxiv_2201_00582/CombinatorialWalks.lean), `cycleWalkCount_mul_prod_factorial_eq_det` and `pathWalkCount_mul_prod_factorial_eq_det` in [`WalkEnumeration.lean`](Papers/arxiv_2201_00582/WalkEnumeration.lean), and `combTheta` / `trajMGF_dirac_eq_combinatorial` in [`CombinatorialMGF.lean`](Papers/arxiv_2201_00582/CombinatorialMGF.lean).

### 4. Marginal summation index in `eq:saddle` (`Main_Combinatorial.tex:388`, `arXiv:2201.00582v2`)

* **Printed statement**: Line 388 writes
  $$\nu_{ij}^* = (\Pi_s)_{ij}\left(\frac{e^{-\eta_j}}{e^{-\epsilon} e^{-\eta_i}}\right)\sum_{k=1}^N \nu_{jk}^*.$$
* **Discrepancy and repair**: Differentiating $\lambda_1[\nu]$ with respect to $\nu_{ij}$ produces $\log(\sum_{k=1}^N \nu_{ik}) - \log \nu_{ij}$, so the marginal sum on the right-hand side is the row sum $\sum_{k=1}^N \nu_{ik}^*$ (matching `eq:righteigenvectors` and `eq:lefteigenvectors`), not $\sum_{k=1}^N \nu_{jk}^*$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_saddle_marginal_index_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) evaluates both sides on the stochastic matrix $P = \bigl(\begin{smallmatrix} 1/3 & 2/3 \\ 1/2 & 1/2 \end{smallmatrix}\bigr)$ at $s = 0$ and the saddle-point matrix $\nu = \bigl(\begin{smallmatrix} 1/7 & 2/7 \\ 2/7 & 2/7 \end{smallmatrix}\bigr)$ ($\epsilon = 0, \eta = 0$), showing the printed right-hand side at $(0, 1)$ gives $8/21 \neq 2/7 = \nu_{01}$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.IsSaddlePoint` in [`SaddlePointSpectral.lean`](Papers/arxiv_2201_00582/SaddlePointSpectral.lean) and `actionFunctional_hasDerivAt_entry` / `isSaddlePoint_iff_deriv_zero` in [`LargeDeviationDuality.lean`](Papers/arxiv_2201_00582/LargeDeviationDuality.lean).

### 5. Sign in exponent of the dominant eigenvalue (`Main_Combinatorial.tex:402`, `arXiv:2201.00582v2`)

* **Printed statement**: Immediately after `eq:connectionspectral` ($\lambda_N[\nu^*] = -\epsilon$), line 402 writes: "since $\lambda_N[\nu^*]$ is a maximum, $e^{\epsilon}$ is the dominant eigenvalue of $\Pi_s$."
* **Discrepancy and repair**: By `eq:righteigenvectors`, `eq:lefteigenvectors`, and `eq:connectionspectral`, the dominant eigenvalue (Perron root) of $\Pi_s$ is $e^{-\epsilon}$, not $e^{\epsilon}$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_eigenvalue_sign_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) evaluates $P_{ij} = \tfrac{1}{2}$, $s_{ij} = \ln 2$, $\nu_{ij} = \tfrac{1}{4}$, $\epsilon = -\ln 2$, $\eta = 0$, proving $\mathrm{perronRoot}(\Pi_s) = e^{-\epsilon} = 2 \neq \tfrac{1}{2} = e^{\epsilon}$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.saddlePoint_exp_neg_eps_eq_perronRoot` and `saddlePoint_isDominantEigenvalue` in [`SaddlePointSpectral.lean`](Papers/arxiv_2201_00582/SaddlePointSpectral.lean).

### 6. Omitted `+` and $\sqrt{\Delta}$ factor in `eq:2stateMomentSpectral` (`Main_Combinatorial.tex:485–486`, `arXiv:2201.00582v2`)

* **Printed statement**: Lines 485–486 omit the `+` sign separating the two bracketed lines and write
  $$\left[\sqrt{(p-q)^2 + 4pq e^s}\,(2 - p - q - \sqrt{\dots})^n + (2 - p - q + \sqrt{\dots})^n\right],$$
  applying $\sqrt{\Delta}$ only to the first term inside the brackets.
* **Discrepancy and repair**: Both powers $(2 - p - q \pm \sqrt{\Delta})^n$ are multiplied by $\sqrt{\Delta}$ (equivalently, $\sqrt{\Delta}$ sits outside the bracket, preceded by `+`). Without $\sqrt{\Delta}$ on the second term, the display fails even at $n = 0$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_twoState_spectral_scale_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) verifies at $n = 0$, $p = q = \tfrac{1}{4}$, $s = 0$ that the printed expression yields $3/2 \neq 1$, while restoring `+` and $\sqrt{\Delta}$ yields $1$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.twoStateSpectralMGF` and `twoState_trajMGF_eq_spectral` in [`TwoStateSpectral.lean`](Papers/arxiv_2201_00582/TwoStateSpectral.lean).

### 7. Omitted linear weights and cross-link term in `eq:action2states` (`Main_Combinatorial.tex:606`, `arXiv:2201.00582v2`)

* **Printed statement**: Line 606 prints the link entropy part of $\lambda[\nu]$ as $-\log \nu_{11} - \log \nu_{22}$.
* **Discrepancy and repair**: Specializing $\lambda_1[\nu]$ (`eq:l1`) to a symmetric two-state measure ($\nu_{12} = \nu_{21}$) yields $-\nu_{11}\log \nu_{11} - 2\nu_{12}\log \nu_{12} - \nu_{22}\log \nu_{22}$; the minimizer equations `eq:minimisernu11`–`eq:minimisernu22` and entropy decomposition `eq:l1links` use the weighted expression.
* **Witness**: [`Papers.arxiv_2201_00582.errata_twoState_action_entropy_weight_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) checks at $\nu_{ij} = \tfrac{1}{4}$ that the exact link contribution equals $2 \ln 2$ while $-\ln \nu_{11} - \ln \nu_{22} = 4 \ln 2$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.twoState_actionFunctional_eq_of_symmetric` in [`TwoStateLargeDeviations.lean`](Papers/arxiv_2201_00582/TwoStateLargeDeviations.lean).

### 8. Parameter condition for negative-$s$ maximizer of $\nu^*_{22}$ when $p < q$ (`Main_Combinatorial.tex:623`, `arXiv:2201.00582v2`)

* **Printed statement**: Line 623 states that "for $p < q$ the maximum of $\nu^*_{22}$ occurs at a finite and negative value of $s$."
* **Discrepancy and repair**: For $0 < p < q < 1$, expressing $\nu^*_{22}$ in terms of $t(s) = \Lambda_+(s) - (1 - p) > 0$ gives the unique global maximum at $t_* = \sqrt{(1 - p)(q - p)/2}$, which corresponds to $s_0 < 0$ ($t_* < t(0) = p$) if and only if $(q - p)(1 - p) < 2 p^2$ (equivalently $q(1 - p) < p(1 + p)$). This holds for the Fig. 4 parameters $p = \tfrac{1}{2}, q = \tfrac{9}{10}$, whereas when $(q - p)(1 - p) \ge 2 p^2$ the global maximum occurs at $s \ge 0$.
* **Witness**: [`Papers.arxiv_2201_00582.errata_twoState_max_neg_discrepancy`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) proves for $p = \tfrac{1}{10}, q = \tfrac{9}{10}$ that $\nu^*_{22}(s) \le \tfrac{1}{100} = \nu^*_{22}(0)$ for all $s \le 0$, whereas $\nu^*_{22}(\ln(19/12)) = \tfrac{1}{77} > \tfrac{1}{100}$, so no global maximum exists at $s < 0$.
* **Repaired formalization**: `Papers.arxiv_2201_00582.twoStateMinimizer22_exists_max_neg_iff` (and its Fig. 4 specialization `twoStateMinimizer22_half_nineTenths_max_neg`) in [`TwoStateLargeDeviations.lean`](Papers/arxiv_2201_00582/TwoStateLargeDeviations.lean).

## Module Architecture

Exported via [`Papers/arxiv_2201_00582.lean`](Papers/arxiv_2201_00582/):

| Module | Contents & Source Correspondence (`Main_Combinatorial.tex`) |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2201_00582/Defs.lean) | Trajectories `pathProb`, observables `observable`, pair empirical measures `pairEmpirical`, jump counts `jumpCount`, tilted matrix `tiltedMatrix`, finite-time MGF `trajMGF`, rate functionals `rateFunctional` / `iidRateFunctional`, action functional `actionFunctional`, driven matrix `drivenMatrix`, and finite-time tilting identities (`eq:Cost`–`eq:l4`, `eq:DrivenProcess`). |
| [`CombinatorialWalks.lean`](Papers/arxiv_2201_00582/CombinatorialWalks.lean) | Matrix-power formula `trajMGF_eq_sum_mul_pow`, walk counts `walkCount` / `cycleWalkCount` / `pathWalkCount`, jump-count change of variables `trajMGF_dirac_eq_sum_box`, multigraph `countMultigraph`, closing-edge invariance `inLaplacianMatrix_submatrix_addClosingEdge`, and Matrix-Tree arborescence counts (`eq:moment_trajectories`, `eq:changeofvariablest`, `eq:Best`, `eq:matrixtreetheorem`). |
| [`WalkEnumeration.lean`](Papers/arxiv_2201_00582/WalkEnumeration.lean) | Edge-permutation bijections yielding exact BEST + Matrix-Tree formulas `cycleWalkCount_mul_prod_factorial_eq_det` and `pathWalkCount_mul_prod_factorial_eq_det` (`eq:Best`, `eq:matrixtreetheorem`, `eq:connectionGTMT`, `eq:ThetaFin`). |
| [`CombinatorialMGF.lean`](Papers/arxiv_2201_00582/CombinatorialMGF.lean) | Active-vertex restriction (`activeVertices`), connectivity vanishing of deleted Laplacian minors and `combTheta` (`combTheta_eq_zero_of_not_reaches_from`, `combTheta_eq_zero_of_not_reaches_to`), exact combinatorial MGF `trajMGF_dirac_eq_combinatorial`, and minor scaling `det_submatrix_inLaplacianMatrix_smul` (`eq:ThetaFin`, `eq:permutationperformed`, lines 332–361). |
| [`SaddlePointSpectral.lean`](Papers/arxiv_2201_00582/SaddlePointSpectral.lean) | Saddle-point conditions `IsSaddlePoint`, Perron–Frobenius eigenvector and root identification (`saddlePoint_rightEigenvector`, `saddlePoint_leftEigenvector`, `saddlePoint_exp_neg_eps_eq_perronRoot`), critical action `saddlePoint_action_eq_neg_eps`, Doob-transform driven process (`drivenMatrix_eq_doobTransform`, `drivenMatrix_isStochasticMatrix`, `drivenMatrix_isStationaryMeasure`), and Legendre–Fenchel action identity (`eq:FinAct`–`eq:LegFenSCGF`). |
| [`LargeDeviationDuality.lean`](Papers/arxiv_2201_00582/LargeDeviationDuality.lean) | Canonical Markov kernel prefix-law bridge (`stochasticMatrixToKernel`, `markovChainPrefixLaw_pairEmpirical_toReal`), discrete KL / contraction bridge (`rateFunctional_eq_discreteKLDiv`, `contractedPairRate`), Radon–Nikodym boundary vanishing (`radon_nikodym_boundary_error_tendsto`), Stirling limit (`tendsto_inv_mul_log_comb_factor_eq_actionGraphEntropy`), SCGF limit (`tendsto_inv_mul_log_trajMGF_eq_log_perronRoot`), Euler–Lagrange derivatives (`actionFunctional_hasDerivAt_entry`, `isSaddlePoint_iff_deriv_zero`), saddle-point existence (`exists_isSaddlePoint_of_pos`), and Legendre–Fenchel duality (`legendreFenchel_sup_eq_rateFunctional`) (Sections 1, 2, 3.3). |
| [`TwoStateSpectral.lean`](Papers/arxiv_2201_00582/TwoStateSpectral.lean) | Two-state Markov chain setup (`twoStateMatrix`, `twoStateTypicalFlux`), spectral decomposition of `Π_s` (`twoStateLambdaPlus`, `twoStateLambdaMinus`, `twoStateTiltedMatrix_isDominantEigenvalue`), exact finite-time MGF `twoStateSpectralMGF`, `twoState_trajMGF_eq_spectral`, and SCGF `twoState_tendsto_scgf` (Sections 4 & 4.1). |
| [`TwoStateCombinatorial.lean`](Papers/arxiv_2201_00582/TwoStateCombinatorial.lean) | Binomial cycle and path MGFs `twoStateCyclesMGF` / `twoStatePathsMGF`, `det(L₀) = T₀₁` evaluation `twoState_det_inLaplacian`, and agreement with `trajMGF` and `twoStateSpectralMGF` (Section 4.2, `eq:2StateCycles`, `eq:2StatePaths`). |
| [`TwoStateContour.lean`](Papers/arxiv_2201_00582/TwoStateContour.lean) | Kronecker-delta contour integral `kroneckerDelta_eq_circleIntegral`, inverse eigenvalues `twoStateZ1` / `twoStateZ2`, contour representations `twoStateCyclesContour` / `twoStatePathsContour`, residue formulas `twoStateCyclesRes` / `twoStatePathsRes`, and equivalence with combinatorial/spectral MGFs (Section 4.2, `eq:2StateCyclesC`–`eq:2StatePathsFin`). |
| [`TwoStateLargeDeviations.lean`](Papers/arxiv_2201_00582/TwoStateLargeDeviations.lean) | State/link splitting (`twoStateActionGraphStates`, `twoStateActionGraphLinks`), weighted two-state action `twoState_actionFunctional_eq_of_symmetric`, minimizers `twoStateMinimizer11`/`12`/`22`, `twoStateMinimizerMatrix_isSaddlePoint`, `s → ±∞` asymptotics (`tendsto_twoState_actionEntropies_atTop`, `tendsto_twoState_actionTilting_atBot`, `tendsto_twoState_actionEntropies_atBot`), and sharp negative-`s` maximizer threshold `twoStateMinimizer22_exists_max_neg_iff` (Section 4.3). |
| [`ErrataWitnesses.lean`](Papers/arxiv_2201_00582/ErrataWitnesses.lean) | Counterexample witnesses and repaired identities for all 8 statement discrepancies in `Main_Combinatorial.tex`. |

## Reused Canonical Foundations

This formalization builds directly on canonical shared definitions and theorems from `Mathlib`,
`TauCeti`, and `PaperLib`:

* Stochastic matrices and stationary distributions (`ProbabilityTheory.IsStochasticMatrix`,
  `ProbabilityTheory.IsStationaryMeasure`), Markov chain prefix laws (`markovChainPrefixLaw`),
  discrete Kullback–Leibler divergence (`InformationTheory.discreteKLDiv`, `Real.klFun`), and
  contraction rate functionals (`TauCeti.Probability.contractedRate`).
* Irreducible and primitive nonnegative matrix Perron–Frobenius spectral theory
  (`Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.perronRoot`, `Matrix.IsDominantEigenvalue`,
  `Matrix.perronProjection`, `Matrix.IsIrreducible.exists_normalized_perron_eigenvectors`).
* Directed multigraph Eulerian BEST theorem, Matrix-Tree in-arborescence theorem, and rotation
  orbit counts (`DirectedMultigraph`, `DirectedMultigraph.card_eulerianCycle`,
  `DirectedMultigraph.det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum`,
  `TauCeti.orbitCount_finRotate`).
* Complex Cauchy contour integration (`CircleIntegral`) and Stirling factorial asymptotics
  (`Stirling.stirlingSeq`).

## Verification

Verified on the current commit with:

* `lake build`
* `lake exe runLinter --no-build`
* `lake env .lake/build/bin/module-system 'Papers.arxiv_2201_00582'`
