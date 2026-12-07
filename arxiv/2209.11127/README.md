# Formalization of arXiv:2209.11127v2 — *Phaseless sampling on square-root lattices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Philipp Grohs and Lukas Liehr, *Phaseless sampling on square-root lattices*
  ([arXiv:2209.11127v2](https://arxiv.org/abs/2209.11127v2))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2209.11127.lean` (`Papers.arxiv_2209_11127`)
- **Reusable `PaperLib` Infrastructure**:
  - `PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral`
  - `PaperLib.Analysis.Gabor.Euclidean`, `PaperLib.Analysis.Gabor.Moyal`,
    `PaperLib.Analysis.Gabor.Ambiguity`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Phaseless sampling on square-root lattices*
- **Author(s)**: Philipp Grohs, Lukas Liehr
- **Copyright**: Copyright © 2024 Philipp Grohs, Lukas Liehr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11127v2 (`arXiv:2209.11127v2`); DOI: https://doi.org/10.1007/s10208-024-09640-3; Found. Comput. Math. 25 (2025) pp.351-374
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Multidimensional Holomorphic Parameter Integrals & Euclidean Gabor Theory (`PaperLib`)**:
   - Formalized Mattner's theorem on complex analyticity of `SFinite` parameter integrals on open
     sets in $\mathbb{C}^d$ without global $L^1$ domination, plus real-subspace positive-measure
     uniqueness for entire functions (`HolomorphicIntegral.lean`).
   - Built dimension-general time-frequency analysis on arbitrary finite-dimensional real inner
     product spaces $E$: unitary translation/modulation/Heisenberg–Weyl shifts, `stft`, Moyal
     orthogonality, weak-integral STFT reconstruction, symmetric cross-ambiguity, Janssen–Moyal
     ambiguity Plancherel identity, and Sussman's global-phase characterization from $V_f f = V_h h$
     and $A(f, f) = A(h, h)$ (`Euclidean.lean`, `Moyal.lean`, `Ambiguity.lean`).
2. **Anisotropic Quadratic-Growth Entire Spaces & Sharp Uniqueness-Set Dichotomy**:
   - Modeled $\mathcal{O}_a^b(\mathbb{C}^d)$ and $\mathcal{O}^b(\mathbb{C}^d)$ as $\mathbb{C}$-linear
     subspaces of entire functions on `Fin d → ℂ`, proving exponential-type perturbation stability,
     monotonicity, Liouville triviality when $a_j > b_j$, 1D Gaussian span when $a = b$, and
     infinite-dimensionality + $L^2(\mathbb{R}^d)$ norm density via dilated tensor-product Hermite
     functions when $a < b$ (`FunctionSpaces.lean`).
   - Formalized both discrete and radial-integral forms of Jensen's formula and both halves of the
     $\liminf_{k \to \infty} \lambda_j(k)/\sqrt{k}$ uniqueness-set dichotomy in
     $\mathcal{O}^b(\mathbb{C}^d)$ — Jensen zero-counting sufficiency below $1/\sqrt{b_j e}$ and
     Weierstrass hyperbolic-sine product counterexample construction above $\sqrt{\pi/b_j}$
     (`UniquenessSets.lean`).
3. **Holomorphic Spectrogram Extension & Rectangular Square-Root Lattice Phase Retrieval**:
   - Proved $|V_\varphi f|^2$ extends from $\mathbb{R}^{2d}$ to an entire function in
     $\mathcal{O}^{(2b, 2\pi^2/a)}(\mathbb{C}^{2d})$ for $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$,
     establishing continuum spectrogram phase retrieval (`SpectrogramAnalyticity.lean`) and
     rectangular square-root lattice uniqueness for $\mathcal{O}_a^b(\mathbb{C}^d)$ windows,
     nonzero exponential-type Gaussian perturbations, and arbitrary multivariate Hermite basis
     windows (`MainResults.lean`).
4. **Full $\mathrm{Sp}(2d, \mathbb{R})$ Metaplectic Representation & Deformed $\mathrm{SL}_2(\mathbb{R})$ Lattices**:
   - Constructed unitary metaplectic lifts for all $S \in \mathrm{Sp}(2d, \mathbb{R})$ in arbitrary
     dimension $d$ (using symmetric pivot factorization when the upper-left block is singular),
     proved Schur irreducibility of the Weyl representation and projective uniqueness of metaplectic
     lifts, and established exact STFT/ambiguity symplectic covariance (`MetaplecticCovariance.lean`).
   - Derived exact forward and pullback $\mathrm{SL}_2(\mathbb{R})$ chirp-Gaussian actions via
     ambiguity matching, proved repaired and unconditional deformed square-root lattice uniqueness
     (`ChirpGaussianDeformed.lean`), proved fractional Fourier eigenfunction invariance of all
     $2\pi$-normalized Hermite functions via creation-operator integration by parts for rotated
     square-root lattices (`RotatedLattices.lean`), analyzed sheared square-root lattices with exact
     cubic threshold $r^3 + r = 1$ ($0.68 < r < 0.69$), and constructed compiling counterexamples
     for all three statement discrepancies in the source paper (`MainResults.lean`, `ShearedLattices.lean`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2209.11127v2`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1.1–1.2: $\sqrt{\mathbb{Z}}$, square-root lattices, clustering | `SquareRootLattice.lean` | `Papers.arxiv_2209_11127.sqrtInt`, `Papers.arxiv_2209_11127.squareRootLattice`, `Papers.arxiv_2209_11127.IsSquareRootLattice`, `Papers.arxiv_2209_11127.IsRectangularSquareRootLattice`, `Papers.arxiv_2209_11127.IsSquareRootLattice.exists_mem_dist_lt`, `Papers.arxiv_2209_11127.not_isSquareRootLattice_mulVec_pi_range_intCast` |
| Theorem 1.1 (`thm:main_result`) | `MainResults.lean` | `Papers.arxiv_2209_11127.norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.exists_memAnisotropicEntire_swapped_not_lpPhaseEquiv` |
| Corollary 1.2 (`cor:polynomial_times_gauss`) | `MainResults.lean` | `Papers.arxiv_2209_11127.expTypeMulGaussianEuclideanLp`, `Papers.arxiv_2209_11127.norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.exists_isExponentialType_zero_not_lpPhaseEquiv` |
| Corollary 1.3 (`cor:hermite`) | `MainResults.lean` | `Papers.arxiv_2209_11127.twoPiHermiteEuclideanLp`, `Papers.arxiv_2209_11127.norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.norm_stft_eqOn_smul_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv` |
| Lemma 2.1 (`lemma:expType`) | `FunctionSpaces.lean` | `Papers.arxiv_2209_11127.MemAnisotropicEntire.mul_of_isExponentialType`, `Papers.arxiv_2209_11127.isExponentialType_eval_mvPolynomial` |
| Proposition 2.2 (`prop:O_properies` (1)–(5)) | `FunctionSpaces.lean` | `Papers.arxiv_2209_11127.anisotropicEntireSubmodule`, `Papers.arxiv_2209_11127.MemAnisotropicEntire.memLp_realRestriction`, `Papers.arxiv_2209_11127.MemAnisotropicEntire.mono`, `Papers.arxiv_2209_11127.not_finite_anisotropicEntireSubmodule`, `Papers.arxiv_2209_11127.dense_range_anisotropicEntireToLp`, `Papers.arxiv_2209_11127.anisotropicEntireSubmodule_self_eq_span`, `Papers.arxiv_2209_11127.anisotropicEntireSubmodule_eq_bot_of_lt` |
| Lemma 2.3 (`lma:elementary_uniqueness`) | `HolomorphicIntegral.lean`, `UniquenessSets.lean` | `Complex.eq_zero_of_volume_real_zeroSet_pos`, `Papers.arxiv_2209_11127.isUniquenessSet_differentiable_image_realToComplex_of_volume_pos` |
| Theorem 2.4 (Jensen, Sec. 2.2) | `UniquenessSets.lean` | `Papers.arxiv_2209_11127.zeroCount`, `Papers.arxiv_2209_11127.circleAverage_log_norm_eq_log_add_integral_zeroCount`, `Papers.arxiv_2209_11127.jensen_integral_formula` |
| Proposition 2.5 (`lma:uniqueness_complex_variables`) | `UniquenessSets.lean` | `Papers.arxiv_2209_11127.isUniquenessSet_quadraticEntire_symmetricSeqSet`, `Papers.arxiv_2209_11127.not_isUniquenessSet_quadraticEntire_symmetricSeqSet`, `Papers.arxiv_2209_11127.isUniquenessSet_quadraticEntire_diagonal` |
| Lemma 3.1 (`lemma:tensor_equality`) | `Ambiguity.lean` | `Gabor.Euclidean.stft_self_eq_iff_lpPhaseEquiv`, `Gabor.Euclidean.ambiguity_self_eq_iff_lpPhaseEquiv` |
| Lemma 3.2 (`lma:holomorphic_integral`) | `HolomorphicIntegral.lean` | `Complex.analyticOnNhd_integral_of_lintegral_norm_le`, `Complex.differentiable_integral_of_norm_le` |
| Corollary 3.3 (`cor`) | `SpectrogramAnalyticity.lean` | `Papers.arxiv_2209_11127.integral_norm_stft_sq_fourier`, `Papers.arxiv_2209_11127.norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire` |
| Lemma 3.4 (`lma:stft_inclusion`) | `SpectrogramAnalyticity.lean` | `Papers.arxiv_2209_11127.spectrogramEntire`, `Papers.arxiv_2209_11127.realRestriction_spectrogramEntire`, `Papers.arxiv_2209_11127.memQuadraticEntire_spectrogramEntire` |
| Sec. 4: $\mathrm{Sp}(2d, \mathbb{R})$, $\mathrm{Mp}(d)$, STFT covariance | `MetaplecticCovariance.lean` | `Papers.arxiv_2209_11127.sl2MulEquivSymplecticGroupOne`, `Papers.arxiv_2209_11127.exists_isMetaplecticLift`, `Papers.arxiv_2209_11127.metaplecticLift`, `Papers.arxiv_2209_11127.IsMetaplecticLift.norm_stft_symm`, `Papers.arxiv_2209_11127.lpPhaseEquiv_linearIsometryEquiv_iff` |
| Theorem 4.1 (`gen`, `bound_cond`) | `ChirpGaussianDeformed.lean`, `ShearedLattices.lean` | `Papers.arxiv_2209_11127.lpPhaseEquiv_isMetaplecticLift_sl2_gaussianWindowLp`, `Papers.arxiv_2209_11127.lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.exists_sl2_literal_bound_not_lpPhaseEquiv` |
| Example 4.2 (Eq. (21) / `eq:rotationmatrix`, Rotated lattices & Hermite windows) | `RotatedLattices.lean` | `Papers.arxiv_2209_11127.sl2Rotation`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Rotation_gaussian_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp`, `Papers.arxiv_2209_11127.lpPhaseEquiv_isMetaplecticLift_sl2Rotation_twoPiHermiteEuclideanLp`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Rotation_twoPiHermite_iff_lpPhaseEquiv` |
| Example 4.3 (Sheared lattices & $r^3 + r = 1$) | `ShearedLattices.lean` | `Papers.arxiv_2209_11127.sl2Shear`, `Papers.arxiv_2209_11127.shearCriticalRoot`, `Papers.arxiv_2209_11127.shearCriticalRoot_bounds`, `Papers.arxiv_2209_11127.inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Shear_of_mem_Ioo_shearCriticalRoot_iff_lpPhaseEquiv`, `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Shear_half_iff_lpPhaseEquiv` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Analysis/SeveralComplexVariables/HolomorphicIntegral.lean` | 775 |
| `PaperLib/Analysis/Gabor/Euclidean.lean` | 908 |
| `PaperLib/Analysis/Gabor/Moyal.lean` | 729 |
| `PaperLib/Analysis/Gabor/Ambiguity.lean` | 989 |
| `Papers/arxiv-2209.11127.lean` | 132 |
| `Papers/arxiv-2209.11127/SquareRootLattice.lean` | 1,209 |
| `Papers/arxiv-2209.11127/FunctionSpaces.lean` | 1,486 |
| `Papers/arxiv-2209.11127/UniquenessSets.lean` | 1,487 |
| `Papers/arxiv-2209.11127/SpectrogramAnalyticity.lean` | 1,016 |
| `Papers/arxiv-2209.11127/MainResults.lean` | 950 |
| `Papers/arxiv-2209.11127/MetaplecticCovariance.lean` | 1,246 |
| `Papers/arxiv-2209.11127/ChirpGaussianDeformed.lean` | 1,074 |
| `Papers/arxiv-2209.11127/RotatedLattices.lean` | 797 |
| `Papers/arxiv-2209.11127/ShearedLattices.lean` | 791 |
| **Total** | **13,589** |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for full documentation (with compiling
Lean counterexamples and sharp repaired theorems) of the three statement discrepancies in the
source paper: (1) the $\mathcal{O}^a_b$ vs. $\mathcal{O}_a^b$ swap in Theorem 1.1, (2) the omitted
$p \neq 0$ condition in Corollary 1.2, and (3) the inverse-pullback chirp, missing factor of $p$,
and swapped step-size exponents in Theorem 4.1.

All statement discrepancies and source-precision notes identified in
`main.tex` (*Phaseless sampling on square-root lattices*, Philipp
Grohs and Lukas Liehr) are documented below: (1) exact source location, (2) mathematical
explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying all remaining
original hypotheses, and (4) sharp repaired theorem(s).

---

### 1. Subscript/Superscript Swap $\mathcal{O}^a_b(\mathbb{C}^d)$ vs. $\mathcal{O}_a^b(\mathbb{C}^d)$ in Theorem 1.1 (`thm:main_result`, lines 208–218, 220)

1. **Source location**:
   - `main.tex`, Section 1.2 (`sec:main_results`),
     Theorem 1.1 (`thm:main_result`), line 209 (and inline prose on line 220).
2. **Counterexample explanation**:
   Line 204 defines $\mathcal{O}_a^b(\mathbb{C}^d)$ with real-decay rate $a \in \mathbb{R}_{>0}^d$
   in the **subscript** and imaginary-growth rate $b \in \mathbb{R}_{>0}^d$ in the **superscript**:
   $$
   |F(x + i y)| \lesssim \prod_{j=1}^d e^{-a_j x_j^2} e^{b_j y_j^2}.
   $$
   Lemma 3.4 (`lma:stft_inclusion`, lines 621–627) proves that for
   $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$, the squared STFT modulus extends to
   $\mathcal{O}^c(\mathbb{C}^{2d})$ with $c = (2 b_1, \dots, 2 b_d, 2\pi^2/a_1, \dots, 2\pi^2/a_d)$,
   and the proof of Theorem 1.1 (lines 676–690) requires $\Lambda$ to be a uniqueness set for
   $\mathcal{O}^c(\mathbb{C}^{2d})$, yielding $\tau_j < \sqrt{1/(2 b_j e)}$ and
   $\nu_j < \sqrt{a_j/(2\pi^2 e)}$.

   However, line 209 prints $0 \neq \varphi \in \mathcal{O}^a_b(\mathbb{C}^d)$ (real decay $b_j$,
   imaginary growth $a_j$) alongside $\tau_j < \sqrt{1/(2 b_j e)}$ and
   $\nu_j < \sqrt{a_j/(2\pi^2 e)}$. Taken literally, choosing arbitrarily small $b_1 > 0$ and
   arbitrarily large $a_1 > 0$ places the standard Gaussian $\varphi(z) = e^{-\pi z^2} \in
   \mathcal{O}_\pi^\pi(\mathbb{C})$ into $\mathcal{O}_b^a(\mathbb{C})$ by monotonicity while making
   both step-size upper bounds arbitrarily large. Concretely, at $d = 1$ with
   $a_1 = 16 \pi^2 e$, $b_1 = 1/(16 e)$, $\varphi(z) = e^{-\pi z^2} \in \mathcal{O}_b^a(\mathbb{C})$,
   and $\tau_1 = \nu_1 = 2 < \sqrt{8}$, a pair of chirped-Gaussian superpositions
   $f = \varphi + i u_0$ and $h = \varphi - i u_0$ in $L^2(\mathbb{R})$ has identical STFT
   magnitudes on $2\sqrt{\mathbb{Z}} \times 2\sqrt{\mathbb{Z}}$ because the interference ratio is
   purely real on $(2\sqrt{\mathbb{Z}})^2$, yet $f \not\sim h$ (at $(x, \omega) = (\sqrt{2}, 0)$,
   $V_\varphi f(\sqrt{2}, 0) = 0 \neq V_\varphi h(\sqrt{2}, 0)$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2209.11127/MainResults.lean`):
   - `Papers.arxiv_2209_11127.exists_memAnisotropicEntire_swapped_not_lpPhaseEquiv`
   - Supporting step-size sharpness witness at $\alpha = 2 > \sqrt{1/(2\pi e)}$:
     `Papers.arxiv_2209_11127.exists_twoPiHermite_zero_step_two_not_lpPhaseEquiv`
4. **Sharp repaired theorem** (`Papers/arxiv-2209.11127/MainResults.lean`):
   Replace $\varphi \in \mathcal{O}^a_b(\mathbb{C}^d)$ (`MemAnisotropicEntire b a φ`) with
   $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ (`MemAnisotropicEntire a b φ`):
   - `Papers.arxiv_2209_11127.norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv`

---

### 2. Omitted Non-Vanishing Hypothesis $p \neq 0$ in Corollary 1.2 (`cor:polynomial_times_gauss`, lines 222–236)

1. **Source location**:
   - `main.tex`, Section 1.2 (`sec:main_results`),
     Corollary 1.2 (`cor:polynomial_times_gauss`), lines 222–236.
2. **Counterexample explanation**:
   Corollary 1.2 quantifies over an arbitrary entire function $p : \mathbb{C}^d \to \mathbb{C}$ of
   exponential type ($|p(z)| \lesssim e^{\sigma \|z\|_1}$) and sets
   $\varphi(x) = p(x) e^{-\gamma \|x\|_2^2}$, without requiring $p \neq 0$ (unlike Theorem 1.1,
   which explicitly assumes $0 \neq \varphi$). The zero function $p \equiv 0$ is entire and of
   exponential type, producing $\varphi = 0 \in L^2(\mathbb{R}^d)$, for which
   $|V_\varphi f(\lambda)| = 0 = |V_\varphi h(\lambda)|$ for all $\lambda$ and all
   $f, h \in L^2(\mathbb{R}^d)$, whereas taking $f = g_0 \neq 0$ and $h = 0$ violates $f \sim h$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2209.11127/MainResults.lean`):
   - `Papers.arxiv_2209_11127.exists_isExponentialType_zero_not_lpPhaseEquiv`
4. **Sharp repaired theorem** (`Papers/arxiv-2209.11127/MainResults.lean`):
   Add the necessary and minimal non-vanishing hypothesis `hp_ne : p ≠ 0` (proven equivalent to
   `expTypeMulGaussianEuclideanLp hγ hp ≠ 0` by `expTypeMulGaussianEuclideanLp_eq_zero_iff`):
   - `Papers.arxiv_2209_11127.norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv`

---

### 3. Inverse-Pullback Chirp, Missing Factor of $p$, and Swapped Step-Size Exponents in Theorem 4.1 (`gen` & `bound_cond`, lines 727–770)

1. **Source location**:
   - `main.tex`, Section 4 (`sec4`), lines 721 and 727–770
     (Theorem 4.1 `gen` and step-size bound `bound_cond`).
2. **Counterexample explanation**:
   Three algebraic slips combine in Theorem 4.1 and its proof so that the literal statement is
   mathematically false on $\mathrm{SL}_2(\mathbb{R})$:
   - **Forward vs. inverse metaplectic action (lines 721, 752, 754–760)**: Under the covariant
     metaplectic intertwining relation $U_S \rho(z) = \rho(S z) U_S$, STFT modulus pullback
     satisfies $|V_\varphi f(S \gamma)| = |V_{U_S^{-1} \varphi}(U_S^{-1} f)(\gamma)|$, so
     $\hat{S} = U_{S^{-1}}$ rather than the forward operator $U_S$. Applying de Gosson's formula to
     $S^{-1} = \bigl(\begin{smallmatrix} d & -b \\ -c & a \end{smallmatrix}\bigr)$ gives chirp
     parameter $(b^2 + d^2)^{-1}(1 + i(ab + cd))$ rather than $(a^2 + b^2)^{-1}(1 + i(ac + bd))$
     (note that for rotations $R_\theta$ and horizontal shears $A_\sigma$, both formulas coincide).
   - **Dropped factor of $p$ in the imaginary cross-term (lines 733, 763)**: Expanding
     $|\exp(-\pi p (1 + i \kappa)(x + i y)^2)| = \exp(-\pi p x^2 + \pi p y^2 + 2\pi p \kappa x y)$
     carries a factor of $p$ in front of $|\kappa|$; dropping $p$ in $q = |ac + bd|$ is valid only
     when $p \le 1$.
   - **Swapped step-size exponents from Erratum #1 (lines 737, 769)**: Plugging
     $\hat{S}\varphi \in \mathcal{O}_{\pi(p-q)}^{\pi(p+q)}(\mathbb{C})$ into the swapped Theorem 1.1
     led line 737 to write $\min\{1/\sqrt{p - q}, \sqrt{p + q}\}$ instead of
     $\min\{1/\sqrt{p + q}, \sqrt{p - q}\}$. Whenever $p_{\mathrm{lit}} = (a^2 + b^2)^{-1}$ and
     $q_{\mathrm{lit}} = |ac + bd|$ are both large with $p_{\mathrm{lit}} - q_{\mathrm{lit}} > 0$
     small, $\min\{1/\sqrt{p_{\mathrm{lit}} - q_{\mathrm{lit}}}, \sqrt{p_{\mathrm{lit}} + q_{\mathrm{lit}}}\}$
     becomes arbitrarily large while $\det(\alpha S) = \alpha^2$ exceeds the uniqueness density
     threshold.

   Explicitly, the rational matrix
   $$
   S = \begin{pmatrix}
     \dfrac{1275260}{12505001} & \dfrac{1225240}{12505001} \\[8pt]
     \dfrac{1563124994999}{6252500500} & \dfrac{1563125005001}{6252500500}
   \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})
   $$
   satisfies $ad - bc = 1$, equal column norms $a^2 + c^2 = b^2 + d^2$ (so its pullback chirp has
   unit modulus $|\gamma_{\mathrm{inv}}(S)| = 1$), $p_{\mathrm{lit}} > 0$, $q_{\mathrm{lit}} > 0$,
   $0 < p_{\mathrm{lit}} - q_{\mathrm{lit}} < 0.011$, $p_{\mathrm{lit}} + q_{\mathrm{lit}} > 95$,
   and at $\alpha = 2$,
   $$
   0 < 2 < \frac{1}{\sqrt{2\pi e}} \min\left\{\frac{1}{\sqrt{p_{\mathrm{lit}} - q_{\mathrm{lit}}}},
   \sqrt{p_{\mathrm{lit}} + q_{\mathrm{lit}}}\right\},
   $$
   yet explicit Gaussian-superposition signals $f, h \in L^2(\mathbb{R})$ have equal Gaussian STFT
   magnitudes on $2 S(\sqrt{\mathbb{Z}})^2$ while $f \not\sim h$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2209.11127/ShearedLattices.lean`):
   - `Papers.arxiv_2209_11127.exists_sl2_literal_bound_not_lpPhaseEquiv`
4. **Sharp repaired theorems** (`Papers/arxiv-2209.11127/ChirpGaussianDeformed.lean`,
   `Papers/arxiv-2209.11127/RotatedLattices.lean`,
   `Papers/arxiv-2209.11127/ShearedLattices.lean`):
   Also relaxing line 728's strict $q > 0$ to $q \ge 0$ so orthogonal rotations $R_\theta$ ($q = 0$,
   Example 4.2) are directly covered:
   - Repaired Theorem 4.1 with $p = (b^2 + d^2)^{-1}$, $q = p |ab + cd| \ge 0$, $p - q > 0$, and
     $0 < \alpha < \frac{1}{\sqrt{2\pi e}} \min\{1/\sqrt{p + q}, \sqrt{p - q}\}$:
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv`,
     `Papers.arxiv_2209_11127.norm_stft_eqOn_smul_gaussian_sl2SquareRootLattice_iff_lpPhaseEquiv`,
     `Papers.arxiv_2209_11127.norm_stft_eqOn_unnormalizedGaussian_sl2SquareRootLattice_iff_lpPhaseEquiv`.
   - Paper-invariant specialization when $b^2 + d^2 \ge 1$ ($p_0 = (b^2 + d^2)^{-1}$,
     $q_0 = |ab + cd|$, $p_0 - q_0 > 0$, directly covering both $R_\theta$ and $A_\sigma$):
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2SquareRootLattice_of_colNorm_ge_one_iff_lpPhaseEquiv`,
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Rotation_gaussian_iff_lpPhaseEquiv`,
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Shear_of_mem_Ioo_shearCriticalRoot_iff_lpPhaseEquiv`.
   - Unconditional $\mathrm{SL}_2(\mathbb{R})$ extension (removing $p - q > 0$ completely via
     weighted Young's inequality for arbitrary $S \in \mathrm{SL}_2(\mathbb{R})$ and arbitrary
     shears $\sigma \in \mathbb{R}$):
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv`,
     `Papers.arxiv_2209_11127.norm_stft_eqOn_sl2Shear_unconditional_iff_lpPhaseEquiv`.

---

### 4. Minor Source Precision Notes (Non-Counterexample)

1. **Measurability assumption in Lemma 2.3 (`lma:elementary_uniqueness`, line 399)**:
   Line 399 assumes $\Lambda \subseteq \mathbb{R}^d$ is Lebesgue measurable with
   $\mathcal{L}^d(\Lambda) > 0$; `Complex.eq_zero_of_volume_real_zeroSet_pos` and
   `Papers.arxiv_2209_11127.isUniquenessSet_differentiable_image_realToComplex_of_volume_pos` prove the
   result in strictly greater generality without any measurability assumption on $\Lambda$ (using
   positive Lebesgue outer measure `0 < volume Λ`, since the real zero set of a continuous entire
   function is automatically closed and Borel measurable).
2. **Closed-polydisc vs. Euclidean-ball neighborhood in Lemma 3.2
   (`lma:holomorphic_integral`, lines 556–567)**:
   Line 563 writes local $L^1$ boundedness over $|z - z_0| \le \delta$; because all norms on
   $\mathbb{C}^d$ are equivalent, local boundedness on closed Euclidean balls and on closed
   $\ell^\infty$ polydiscs are equivalent, and `Complex.differentiable_integral_of_norm_le` proves
   analyticity and holomorphy on open subsets for arbitrary `SFinite` measures with $\mu$-a.e.
   holomorphic integrands.
3. **Exact algebraic definition of the critical shear parameter $r \approx 0.68$ (Example 4.3,
   line 802)**:
   Line 802 writes $(1 + \sigma^2)^{-1} - |\sigma| > 0 \iff \sigma \in (-r, r)$ where
   $r \approx 0.68$. `Papers.arxiv_2209_11127.shearCriticalRoot` constructs the exact unique real root of
   $r^3 + r = 1$, proves tight rational bounds $68/100 < r < 69/100$
   (`Papers.arxiv_2209_11127.shearCriticalRoot_bounds`), and proves the exact equivalence
   `Papers.arxiv_2209_11127.inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot`.
