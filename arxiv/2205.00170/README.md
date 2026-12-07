# Quantum Tomography and Schwinger's Picture of Quantum Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Florio M. Ciaglia, Fabio Di Cosmo, Alberto Ibort, and Giuseppe Marmo, *Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`, source file `Tomography_koopman_revision_submitted.tex`), six minor formula or hypothesis discrepancies were identified in the compiled text. In each case, the Lean formalization both proves a counterexample to the literal source statement and establishes the amended theorem.

---

### 1. Homogeneity of the Two-Dimensional Classical Radon Transform
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 196–209.
- **Source statement**: For $\tilde{f}(\lambda; \mu, \nu) = \int_{\mathbb{R}^2} f(q,p)\,\delta(\lambda - \mu q - \nu p)\,\mathrm{d}q\,\mathrm{d}p$, the third bullet item states $\tilde{f}(c\lambda; \mu, \nu) = \frac{1}{c}\tilde{f}(\lambda; \mu, \nu)$ for all $c > 0$.
- **Note**: Scaling only the offset $\lambda \mapsto c\lambda$ without scaling $(\mu, \nu) \mapsto (c\mu, c\nu)$ shifts the line $\mu q + \nu p = \lambda$ to $\mu q + \nu p = c\lambda$ rather than rescaling the Dirac delta argument. Homogeneity of degree $-1$ holds under simultaneous scaling in all three variables: $\tilde{f}(c\lambda; c\mu, c\nu) = c^{-1}\tilde{f}(\lambda; \mu, \nu)$ for $c > 0$.
- **Formalized results** (`Papers/arxiv_2205_00170/ClassicalRadon.lean`):
  - Counterexample: `exists_classicalRadon_single_scaling_counterexample` (using the standard 2D Gaussian probability density `stdGaussian2D` at $\lambda = 0$, $(\mu, \nu) = (1, 0)$, and $c = 2$).
  - Amended theorem: `classicalRadon_homog`.

---

### 2. Strict Inequality in the Bisection Frame Lower Bound and Balanced Subspace Restriction
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 485–518 (Theorem 1 and its proof).
- **Source statement**: For $n > 2$, the proof derives
  $$\mathrm{Tr}_n(P\Psi^\dagger P\Psi) + \frac{1}{n-1}\mathrm{Tr}_n((\mathbf{I}-P)\Psi^\dagger(\mathbf{I}-P)\Psi) > \frac{1}{n-1}\|\psi\|^2_{\mathcal{L}^2(\mathcal{G})}$$
  for every $\psi \in \mathcal{L}^2(\mathcal{G}(\Omega))$ and concludes that $\{\chi_b \mid b \in \mathcal{S}_n\}$ is a frame for all of $\mathcal{L}^2(\mathcal{G}(\Omega))$.
- **Note**: Two refinements are needed:
  1. The trace identity evaluates to $\mathrm{Tr}_n(P\Psi^\dagger P\Psi) + \frac{1}{n-1}\mathrm{Tr}_n((\mathbf{I}-P)\Psi^\dagger(\mathbf{I}-P)\Psi)$, omitting the cross blocks $P\Psi^\dagger(\mathbf{I}-P)$ and $(\mathbf{I}-P)\Psi^\dagger P$ because every permutation matrix $U(b)$ commutes with $P$. Consequently, the off-diagonal blocks $\mathcal{H}_{01} \oplus \mathcal{H}_{10}$ lie in the kernel of the frame operator, so $\{\chi_b\}$ is a frame on the balanced subspace $\mathcal{H}_{\mathrm{bal}} = \mathcal{H}_{00} \oplus \mathcal{H}_{11}$ rather than on all of $\mathcal{L}^2(\mathcal{G}(\Omega))$.
  2. On $\mathcal{H}_{\mathrm{bal}}$, when $P\Psi P = 0$ and $\Psi = (\mathbf{I}-P)\Psi(\mathbf{I}-P) \neq 0$, both sides equal $\frac{1}{n-1}\|\psi\|^2$, so the lower frame bound holds with non-strict inequality ($\ge$) and is sharp.
- **Formalized results** (`Papers/arxiv_2205_00170/BisectionFrame.lean`):
  - Counterexamples: `not_isFrame_permChi_full` (kernel obstruction on the full Hilbert space) and `exists_strict_lower_frame_bound_counterexample` (attaining equality in the lower bound).
  - Amended theorems: `hasBounds_balancedSubspace_permChi`, `isFrame_balancedSubspace_permChi`, and `exists_balancedSubspace_lower_sharpness`.

---

### 3. Frame Metric Operator $S$ and Tomographic Reconstruction Formula on $\mathcal{L}^2(\mathcal{G}(\Omega))$
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 520–553 (the reconstruction formula).
- **Source statement**: The source writes $S = \frac{1}{d-1}[\mathbb{I} + (d-2)\Pi]$ on $\mathcal{L}^2(\mathcal{G}(\Omega))$ and expands $\omega(A_f) = \frac{1}{n}\langle \varphi \mid f \rangle = \frac{1}{n!}\sum_{b\in\mathcal{S}_n} F_\varphi(b)\langle \chi^b \mid f \rangle$ for an arbitrary state $\varphi$.
- **Note**: As noted in Item 2, the frame operator $S = \mathfrak{F}^*\mathfrak{F}$ vanishes on the off-diagonal blocks $\mathcal{H}_{01} \oplus \mathcal{H}_{10}$ (`bisectionFrameOp_eq`), so $S = \Pi_{00} + \frac{1}{n-1}\Pi_{11}$ rather than $\frac{1}{d-1}[\mathbb{I} + (d-2)\Pi]$. Correspondingly, the dual-frame expansion reconstructs the balanced projection $\frac{1}{n}\langle (\Pi_{00} + \Pi_{11})\varphi \mid f \rangle$, which agrees with $\omega(A_f) = \frac{1}{n}\langle \varphi \mid f \rangle$ if and only if $\varphi$ lies in `balancedSubspace Ω` (equivalently, $\Phi$ commutes with $P$).
- **Formalized results** (`Papers/arxiv_2205_00170/BisectionTomogramRealizability.lean`):
  - Counterexamples: `exists_frameOp_ne_paperFormula` and `exists_reconstruction_ne_normalFunctional`.
  - Amended theorems: `bisectionFrameOp_eq` (in `BisectionFrame.lean`), `radon_reconstruction_eq`, and `radon_reconstruction_eq_of_mem_balanced`.

---

### 4. Character Formula for Translations in the Affine Group $\mathrm{Aff}_n$
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 568–575.
- **Source statement**: For $g = (\mu, l) \in \mathrm{Aff}_n$ acting by $\sigma_{(\mu,l)}(j) = \mu j + l$ over $\mathbb{F}_n$, the source states $\mathrm{Tr}(U(g)) = 0$ for $g = (1, l)$ and $\mathrm{Tr}(U(g)) = 1$ for $g = (\mu, l)$ with $\mu \neq 1$.
- **Note**: When $\mu = 1$ and $l = 0$, $\sigma_{(1,0)}$ is the identity permutation fixing all $n$ elements of $\mathbb{F}_n$, so $\mathrm{Tr}(U(1,0)) = n$; the trace vanishes only for non-trivial translations $l \neq 0$.
- **Formalized results** (`Papers/arxiv_2205_00170/AffineRadon.lean`):
  - Counterexample: `exists_aff_translation_trace_ne_zero`.
  - Amended theorem: `trace_permMatrix_affPerm`.

---

### 5. Affine Eigenbases, Prime-Dimension Weyl Pairs, and DSF Phase Scaling
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 612–633.
- **Source statements & discrepancies**:
  - **(5a) Intermediate $2\pi/n$ vs. $2\pi/(n - 1)$ exponent and fixed-point indexing of the $p + 1$ affine bases** (lines 612–623): In the dilation discrete-log expansion (`arXiv:2205.00170v1`, line 613), the intermediate step prints $\exp(i\frac{2\pi}{n} m (\log s - \log r - \log\mu))/(n - 1)$ before correcting the root-of-unity denominator to $n - 1$ on lines 614–616 (`aff_radon_dilation_dlog_dft`). Moreover, line 621 writes $\{\lvert m \rangle\}, \{\lvert m_{l/\mu}\rangle \mid l = 0, 1, \dots, n-1\}$; algebraically, the multiplicative Fourier eigenbasis of $(\mu, l)$ ($\mu \neq 1$) depends only on its unique fixed point $j_0 = -l/(\mu - 1) \in \mathbb{F}_p$, and varying $j_0 \in \mathbb{F}_p$ together with the additive Fourier basis yields $p + 1$ orthonormal bases of $\mathbb{C}^p$ (`affEigenbases p`) that are not mutually unbiased (`not_isMutuallyUnbiased_aff`).
  - **(5b) Prime-dimension and primitive-root hypotheses for Weyl MUBs** (lines 625–626): The text states that if $XY = \omega YX$ with $\omega$ an $n$-th root of unity, the eigenbases of $X, Y, XY^k$ ($k = 1, \dots, n-1$) are mutually unbiased. This holds when $n$ is prime and $\omega$ is a primitive $n$-th root of unity, whereas in composite dimensions (such as $n = 4$) or for non-primitive roots (such as $\omega = 1$), the eigenbases of $XY^k$ fail to be mutually unbiased with $X$ or $Y$.
  - **(5c) Missing $2\pi/p$ factor and modular $2^{-1}$ in the DSF phase $S_r(j)$** (lines 626–633): Line 627 writes $V_r(k, j) = \exp(i(S_r(k) - S_r(j)))$ with $S_r(j) = \frac{r}{2} j(j - 1)$ and $\tilde{U}(r)(k, j) = \exp(i(S_r(j) - S_r(k)))\,\delta(k - j - 1)$, omitting the discrete phase factor $2\pi/p$ (and modular inverse $2^{-1} \in \mathbb{Z}/p\mathbb{Z}$ for odd prime $p$). Without the $2\pi/p$ factor, already at odd prime $p = 3$ and $r = 1$ the squared inner product between normalized eigenvectors of $X_3$ and $\tilde{U}(1)$ is $(5 + 4\cos 1)/9 \neq 1/3$ (`exists_dsf_unscaled_not_mub`). Including the $2\pi/p$ factor with $S_r(j) = r \cdot 2^{-1} j(j - 1) \in \mathbb{Z}/p\mathbb{Z}$ (`dsfPhase`) makes $\tilde{U}(r) = D_r^\dagger X_p D_r = X_p Z_p^{-r}$ unitary of order $p$, generating a representation of $(\mathbb{Z}/p\mathbb{Z}, +)$ whose eigenbases form $p + 1$ mutually unbiased bases.
- **Formalized results**:
  - `Papers/arxiv_2205_00170/AffineRadon.lean`: `aff_radon_dilation_dlog_dft`, `affEigenbases`, and `not_isMutuallyUnbiased_aff` (5a).
  - `Papers/arxiv_2205_00170/WeylMUBs.lean`: `exists_nonPrimitive_weyl_mub_counterexample`, `exists_composite_weyl_mub_counterexample` (5b), `exists_dsf_unscaled_not_mub` (5c), `dsfTransOp_mem_unitaryGroup`, `dsfTransOp_pow_card`, `dsfTransOpPowHom`, and the prime-dimension Weyl–Heisenberg MUB theorems `weyl_mub_of_commutation`, `isMutuallyUnbiased_weylMUB`, and `isMutuallyUnbiased_weylMUB_fin`.

---

### 6. Normalization and Sufficiency in the Tomogram Realizability Criterion
- **Source location**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`), lines 637–641.
- **Source statement**: A family of probability distributions $\mathcal{P} = \{p^{(b)}_m \mid b \in \mathcal{S}\}$ is stated to be realizable as the tomograms of a quantum state if and only if
  $$\varphi = \frac{1}{n!}\sum_{b\in\mathcal{S}} \left(\sum_{m=0}^{n-1} p^{(b)}_m e^{i\theta_m(b)}\right) \lvert \chi^b \rangle$$
  is a positive semidefinite function on $\mathcal{G}(\Omega)$.
- **Note**:
  1. Compared with the reconstruction formula $\frac{1}{n}\langle \varphi \mid f \rangle = \frac{1}{n!}\sum_b F_\varphi(b)\langle \chi^b \mid f \rangle$, the formula omits the overall factor of $n$, giving normalized trace $\tau(\varphi) = 1/n \neq 1$.
  2. Even after including the factor of $n$ (defining `tomogramReconstruct`), positive semidefiniteness and unit normalized trace of the balanced reconstruction $\varphi_0$ are necessary for a balanced state, but not sufficient for arbitrary probability distributions: on $n = 3$, permutations $\sigma$ and $\sigma^{-1}$ share the same eigenbasis (so any realizing state must assign identical probabilities to $\sigma$ and $\sigma^{-1}$), yet assigning distinct probability vectors to $(0\,1\,2)$ and $(0\,2\,1)$ can still produce a strictly positive definite, unit-trace balanced matrix $\Phi_0$ that does not reproduce the given probabilities.
- **Formalized results** (`Papers/arxiv_2205_00170/BisectionTomogramRealizability.lean`):
  - Counterexamples: `exists_paperTomogramReconstruction_trace_ne_one` and `exists_normalizedTomogramReconstruction_posDef_unrealizable`.
  - Repaired characterizations: `balanced_tomogram_realizable_iff` and `tomogram_realizable_iff`.

## Source & Attribution

- **Title**: *Quantum Tomography and Schwinger's Picture of Quantum Mechanics*
- **Author(s)**: Florio M. Ciaglia, Fabio Di Cosmo, Alberto Ibort, Giuseppe Marmo
- **Copyright**: Copyright © 2022 Florio M. Ciaglia, Fabio Di Cosmo, Alberto Ibort, Giuseppe Marmo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00170 (`arXiv:2205.00170v1`); DOI: https://doi.org/10.1088/1751-8121/ac7591; Journal of Physics A: Mathematical and Theoretical, Volume 55, Number 27, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Formalized source**: `Tomography_koopman_revision_submitted.tex` (`arXiv:2205.00170v1`, Sections 2–4; in Section 3, the operator-distributional motivating displays at lines 213–220 are explicitly designated by the authors at line 224 as formal heuristic expressions prior to passing to finite-dimensional spin tomography in Section 4).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2205_00170`.
- **Statement clarifications**: Six minor formula or hypothesis discrepancies in the compiled source text were identified during formalization; each is documented in `## Formalization Notes` alongside both a compiling counterexample to the literal source wording and the repaired Lean theorem.

## Module & Theorem Inventory

1. **`Papers.arxiv_2205_00170.PhysicalSystems`** (`Papers/arxiv_2205_00170/PhysicalSystems.lean`, Section 2):
   - Dynamical evolution propagators (`IsEvolutionPropagator`, `IsForwardPropagator`, `IsOneParamEvolution`, `timeDiffPropagator`).
   - Classical statistical pushforward (`classicalStatMap`) and $L^2(\mu)$ Koopman isometries/unitaries (`koopmanOp`, `koopmanCLM`, `koopmanFlowUnitary`).
   - Schrödinger ray expectation values, dispersion identity (`schrodinger_dispersion_eq`), pure-state density operators (`pureStateDensity`, `pureState_bornPMF_apply_toReal`), unitary Schrödinger evolution (`unitary_schrodinger_evolution`), Jordan product (`jordanProd`, `isSelfAdjoint_jordanProd`, `exists_cstar_selfAdjoint_mul_not_selfAdjoint`), and Heisenberg inner automorphisms (`innerAut`, `innerAut_isEvolutionPropagator`).
2. **`Papers.arxiv_2205_00170.WeylGroupAlgebra`** (`Papers/arxiv_2205_00170/WeylGroupAlgebra.lean`, Section 3):
   - Weyl commutation relations (`IsWeylSystem`, `isWeylSystem_iff_commutator`), Schrödinger $L^2(\mathbb{R})$ representation (`shiftUnitary`, `unimodularMultUnitary`, `schrodingerWeyl`, `isWeylSystem_schrodingerWeyl`, `exists_schrodingerWeyl_real_noncommute`), and discrete $\mathbb{Z}/3\mathbb{Z}$ Weyl system (`exists_discrete_schrodingerWeyl_zmod3`).
   - Finite-group convolution algebras and representation homomorphisms (`GroupConvAlgebra`, `groupConvAlgEquiv`, `repAlgHom`, `exists_noncomm_groupConvAlgebra_perm3`).
   - Symplectic Fourier synthesis, symmetric Weyl displacement and quantization pairing, Wigner transform, and pure-state Wigner negativity witness (`symplecticFourierSynthesis`, `weylDispOp`, `weylDispOp_eq_phase_mul_shift`, `inner_weylDispOp`, `weylQuantizationPairing`, `weylQuantizationPairing_eq`, `wignerTransform`, `wignerTransform_im_eq_zero`, `exists_pureState_wignerTransform_neg`).
3. **`Papers.arxiv_2205_00170.ClassicalRadon`** (`Papers/arxiv_2205_00170/ClassicalRadon.lean`, Section 3):
   - Classical Radon transform on $\mathbb{R}^2$, bridge to `MeasureTheory.realRadonTransform`, Fourier slice theorem, and planar Radon Fourier inversion (`classicalRadon`, `classicalRadon_eq_arcLength_integral`, `classicalRadon_eq_realRadonTransform`, `classicalRadon_nonneg`, `classicalRadon_integrable_and_integral_eq`, `classicalRadon_fourierSlice`, `classicalRadon_inversion`, `classicalRadon_inversion_stdGaussian2D`).
   - Joint homogeneity `classicalRadon_homog` and Gaussian counterexample `exists_classicalRadon_single_scaling_counterexample` to single-variable scaling (`## Formalization Notes` item 1).
4. **`Papers.arxiv_2205_00170.QubitTomography`** (`Papers/arxiv_2205_00170/QubitTomography.lean`, Section 4.1):
   - Hilbert–Schmidt inner product and Parseval/dual-frame quorum reconstruction (`hsInner`, `quorum_parseval_iff_identity_decomposition`, `quorum_reconstruction_of_parseval`, `quorum_reconstruction_of_dual_frame`).
   - Qubit Pauli matrices (`sigma1`, `sigma2`, `sigma3`), non-orthogonal projector basis `qubitProj`, dual basis `qubitDual`, and orthonormal basis `qubitOrthoBasis` (`qubitProj_reconstruction`, `linearIndependent_qubitProj`, `span_qubitProj_eq_top`).
5. **`Papers.arxiv_2205_00170.QubitBlochAndPOVMs`** (`Papers/arxiv_2205_00170/QubitBlochAndPOVMs.lean`, Section 4.1):
   - Qubit Pauli tomograms (`pauliTomogram`, `pauliTomogramReal`), `TauCeti.pauli` bridges (`sum_pauliVec_eq_tauCeti_pauli`, `blochMatrix_eq_tauCeti_pauli`), and Bloch-ball density and pure-state characterizations (`bloch_reconstruction`, `blochMatrix_posSemidef_iff`, `blochMatrix_posDef_iff`, `density_matrix_bloch_sphere`).
   - Three mutually unbiased Pauli bases (`IsMutuallyUnbiased`, `pauliMUB`, `isMutuallyUnbiased_pauliMUB`) and the symmetric informationally complete qubit POVM (`sicPOVM`, `sum_sicPOVM_eq_one`, `trace_sicPOVM_mul`, `sicPOVM_reconstruction`, `linearIndependent_sicPOVM`, `span_sicPOVM_eq_top`).
6. **`Papers.arxiv_2205_00170.GroupoidExactSequence`** (`Papers/arxiv_2205_00170/GroupoidExactSequence.lean`, Section 4.2):
   - Exact sequence $1 \to \mathcal{G}_0 \to \mathcal{G} \to \mathcal{G}(\Omega) \to 1$ of a preconnected groupoid (`anchorFunctor`, `isotropySubgroupoid`, `im_isotropyHom_eq_ker_anchorFunctor`, `im_anchorFunctor_eq_top_of_isPreconnected`, `isotropyVertexMulEquiv_of_isPreconnected`) and splitting isomorphism `splitEquivalence` (`exists_connected_groupoid_splitting`).
7. **`Papers.arxiv_2205_00170.PairGroupoidAlgebra`** (`Papers/arxiv_2205_00170/PairGroupoidAlgebra.lean`, Section 4.2):
   - Pair-groupoid convolution $*$-algebra isomorphism `pairGroupoidStarAlgEquiv : PairGroupoidAlgebra Ω ≃⋆ₐ[ℂ] Matrix Ω Ω ℂ`.
   - Hilbert space `L2PairGroupoid Ω`, left regular representation (`leftRegularRep`, `leftRegularRep_injective`), tracial state `tracialState`, characterization of positive semidefinite groupoid functions (`isPosSemidefGroupoidFunc_iff_posSemidef`), normal states (`existsUnique_normalFunctional_of_positive_normalized`), and global bisections (`GroupoidBisection`, `pairGroupoidBisectionEquiv`).
8. **`Papers.arxiv_2205_00170.BisectionFrame`** (`Papers/arxiv_2205_00170/BisectionFrame.lean`, Section 4.3):
   - Unitary permutation representation `permUnitary`, four-block orthogonal decomposition (`blockProj00`, `blockProj01`, `blockProj10`, `blockProj11`), and balanced subspace `balancedSubspace Ω`.
   - Exact frame operator formula `bisectionFrameOp_eq`, frame bounds, sharpness, and non-tightness on `balancedSubspace Ω` (`hasBounds_balancedSubspace_permChi`, `isFrame_balancedSubspace_permChi`, `exists_balancedSubspace_upper_sharpness`, `exists_balancedSubspace_lower_sharpness`, `not_isTight_balancedSubspace_permChi`), kernel obstruction on the full space (`not_isFrame_permChi_full`), and equality witness (`exists_strict_lower_frame_bound_counterexample`, `## Formalization Notes` item 2).
9. **`Papers.arxiv_2205_00170.BisectionTomogramRealizability`** (`Papers/arxiv_2205_00170/BisectionTomogramRealizability.lean`, Section 4.3):
   - Pseudoinverse frame operator `bisectionFramePinv`, dual frame `bisectionDualChi`, groupoid Radon map `radonMap`, and balanced-subspace reconstruction (`radon_reconstruction_eq`, `radon_reconstruction_eq_of_mem_balanced`, `exists_reconstruction_ne_normalFunctional`, `## Formalization Notes` item 3).
   - Eigenbasis tomograms (`eigenbasisTomogram`, `eigenbasisTomogram_isProbability`, `radonMap_eq_sum_eigenbasis`), reconstruction operator `tomogramReconstruct`, counterexamples (`exists_paperTomogramReconstruction_trace_ne_one`, `exists_normalizedTomogramReconstruction_posDef_unrealizable`), and repaired realizability characterizations (`balanced_tomogram_realizable_iff`, `tomogram_realizable_iff`, `## Formalization Notes` item 6).
10. **`Papers.arxiv_2205_00170.AffineRadon`** (`Papers/arxiv_2205_00170/AffineRadon.lean`, Section 4.3):
    - Affine subgroup $\mathrm{Aff}_p \le \mathrm{Perm}(\mathbb{F}_p)$ (`affSubgroup`, `card_affSubgroup`, `instIsMultiplyPretransitiveAffSubgroup`), affine Radon reconstruction (`aff_radon_reconstruction_eq`, `aff_radon_reconstruction_eq_of_mem_balanced`), repaired character formula (`trace_permMatrix_affPerm`, `exists_aff_translation_trace_ne_zero`, `## Formalization Notes` item 4), canonical primitive root and discrete logarithm (`primitiveRootUnits`, `isPrimitiveRoot_primitiveRootUnits`, `dlogAdd`), additive and multiplicative discrete-log Fourier transforms (`aff_radon_translation_dft`, `aff_radon_dilation_dlog_dft`), and non-MUB witness for the $p + 1$ affine bases (`affEigenbases`, `not_isMutuallyUnbiased_aff`, `## Formalization Notes` item 5a).
11. **`Papers.arxiv_2205_00170.WeylMUBs`** (`Papers/arxiv_2205_00170/WeylMUBs.lean`, Section 4.3):
    - Prime-dimension Weyl–Heisenberg mutually unbiased bases (`weyl_mub_of_commutation`, `isMutuallyUnbiased_of_commutation`, `weylMUB`, `isMutuallyUnbiased_weylMUB`, `isMutuallyUnbiased_weylMUB_fin`), discrete Schwinger function (DSF) operators and their unitary $\mathbb{Z}/p\mathbb{Z}$ power representations (`dsfPhase`, `dsfMatrix`, `dsfTransOp_eq_shift_mul_clock_pow`, `dsfTransOp_mem_unitaryGroup`, `dsfTransOp_pow_card`, `dsfTransOpPowHom`), and counterexamples for non-primitive roots, composite dimensions, and unscaled DSF phases (`exists_nonPrimitive_weyl_mub_counterexample`, `exists_composite_weyl_mub_counterexample`, `exists_dsf_unscaled_not_mub`, `## Formalization Notes` items 5b and 5c).
